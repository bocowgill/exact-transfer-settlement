/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Circuit
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Tactic

/-!
# Compilation of arbitrary rational polynomials

Addition reads the outputs of two independent blocks. Multiplication first stores both
inputs with fixed positive shifts, then uses the product instruction. The affine readout
undoes the shifts by the identity (u - M)(v - N) = uv - Nu - Mv + MN.
-/

@[expose] public section

open scoped BigOperators
open ExactSettlement.Instructions.Circuit

namespace ExactSettlement.Instructions

variable {X I : Type}

/-- A compiled polynomial comes with a finite circuit, an affine output, and its correctness
certificate on the entire input box. -/
structure Compiled (B : ℝ) (p : MvPolynomial X ℚ) where
  Registers : Type
  finiteRegisters : Fintype Registers
  code : Circuit X Registers
  valid : code.Valid B
  output : Affine (X ⊕ Registers)
  correct : ∀ x, InBox B x →
    output.real (join x (code.run x)) = p.eval₂ (Rat.castHom ℝ) x

namespace Compiled

variable {B : ℝ}

def constant (q : ℚ) : Compiled B (MvPolynomial.C q : MvPolynomial X ℚ) where
  Registers := Empty
  finiteRegisters := inferInstance
  code := empty X
  valid := empty_valid B
  output := .constant q
  correct := by intro x _; simp [Affine.real, Affine.eval]

def coordinate (i : X) : Compiled B (MvPolynomial.X i : MvPolynomial X ℚ) where
  Registers := Empty
  finiteRegisters := inferInstance
  code := empty X
  valid := empty_valid B
  output := .coordinate (.inl i)
  correct := by intro x _; simp [Affine.real, Affine.eval]

noncomputable def add {p q : MvPolynomial X ℚ} (c : Compiled B p) (d : Compiled B q) :
    Compiled B (p + q) := by
  letI := c.finiteRegisters
  letI := d.finiteRegisters
  refine ⟨c.Registers ⊕ d.Registers, inferInstance, c.code.parallel d.code,
    parallel_valid c.valid d.valid,
    .add (c.output.reindex embedLeft) (d.output.reindex embedRight), ?_⟩
  intro x hx
  simp only [Affine.real, Affine.eval, Affine.eval_reindex, join_embedLeft,
    join_embedRight, parallel_run_left, parallel_run_right, MvPolynomial.eval₂_add]
  exact congrArg₂ (· + ·) (c.correct x hx) (d.correct x hx)

theorem exists_shift {A : Type} (hB : 0 ≤ B) (c : Circuit X A)
    (hc : c.Valid B) (a : Affine (X ⊕ A)) :
    ∃ K : ℕ, ∀ x, InBox B x →
      1 < (Affine.add (.constant (K : ℚ)) a).real (join x (c.run x)) := by
  obtain ⟨C, _, hC⟩ := hc.bounded
  obtain ⟨E, _, hE⟩ := affine_bounded a (hB.trans (le_max_left B C))
  obtain ⟨K, hK⟩ := exists_nat_gt (1 + E)
  refine ⟨K, fun x hx ↦ ?_⟩
  have hb : ∀ j, |join x (c.run x) j| ≤ max B C := fun
    | .inl i => (hx i).trans (le_max_left _ _)
    | .inr i => by
      simp only [join_inr, abs_of_pos (zero_lt_one.trans (hc.intended_interior x hx i))]
      exact (hC x hx _ 0 le_rfl (hc.solves_run hx) i).trans (le_max_right _ _)
  have hlow : -E ≤ a.real (join x (c.run x)) := (abs_le.mp (hE _ hb)).1
  change 1 < (Rat.castHom ℝ) (K : ℚ) + a.real (join x (c.run x))
  have hcast : (Rat.castHom ℝ) (K : ℚ) = (K : ℝ) := by simp
  rw [hcast]
  linarith

noncomputable def mul {p q : MvPolynomial X ℚ} (hB : 0 ≤ B)
    (c : Compiled B p) (d : Compiled B q) : Compiled B (p * q) := by
  letI := c.finiteRegisters
  letI := d.finiteRegisters
  let e := c.code.parallel d.code
  have he := parallel_valid c.valid d.valid
  let a := c.output.reindex (embedLeft (D := d.Registers))
  let b := d.output.reindex (embedRight (A := c.Registers))
  let M := (exists_shift hB e he a).choose
  let L := Affine.add (.constant (M : ℚ)) a
  let e₁ := e.appendAffine L
  have he₁ := appendAffine_valid hB he (exists_shift hB e he a).choose_spec
  let b₁ := b.reindex (embedLeft (D := Unit))
  let N := (exists_shift hB e₁ he₁ b₁).choose
  let e₂ := e₁.appendAffine (.add (.constant (N : ℚ)) b₁)
  have he₂ := appendAffine_valid hB he₁ (exists_shift hB e₁ he₁ b₁).choose_spec
  let u : ((c.Registers ⊕ d.Registers) ⊕ Unit) ⊕ Unit := .inl (.inr ())
  let v : ((c.Registers ⊕ d.Registers) ⊕ Unit) ⊕ Unit := .inr ()
  let e₃ := e₂.appendProduct u v
  let out : Affine (X ⊕ ((((c.Registers ⊕ d.Registers) ⊕ Unit) ⊕ Unit) ⊕ Bool)) :=
    Affine.add (.coordinate (.inr (.inr true))) (.add
    (.scale (-(N : ℚ)) (.coordinate (.inr (.inl u)))) (.add
    (.scale (-(M : ℚ)) (.coordinate (.inr (.inl v))))
    (.constant ((M : ℚ) * (N : ℚ)))))
  refine ⟨_, inferInstance, e₃, appendProduct_valid he₂ u v, out, ?_⟩
  intro x hx
  have ha : a.real (join x (e.run x)) = p.eval₂ (Rat.castHom ℝ) x := by
    simpa [a, e, Affine.real] using c.correct x hx
  have hb : b.real (join x (e.run x)) = q.eval₂ (Rat.castHom ℝ) x := by
    simpa [b, e, Affine.real] using d.correct x hx
  have hu : e₂.run x u = (M : ℝ) + p.eval₂ (Rat.castHom ℝ) x := by
    change e₁.run x (.inr ()) = _
    rw [appendAffine_run_right]
    change (Rat.castHom ℝ) (M : ℚ) + a.real (join x (e.run x)) = _
    rw [ha, show (Rat.castHom ℝ) (M : ℚ) = (M : ℝ) by simp]
  have hv : e₂.run x v = (N : ℝ) + q.eval₂ (Rat.castHom ℝ) x := by
    change (e₁.appendAffine (.add (.constant (N : ℚ)) b₁)).run x (.inr ()) = _
    rw [appendAffine_run_right]
    change (Rat.castHom ℝ) (N : ℚ) + b₁.real (join x (e₁.run x)) = _
    rw [show b₁.real (join x (e₁.run x)) = b.real (join x (e.run x)) by
      simp [b₁, Affine.real, e₁], hb, show (Rat.castHom ℝ) (N : ℚ) = (N : ℝ) by simp]
  change ((e₂.appendProduct u v).run x (.inr true) +
      ((Rat.castHom ℝ) (-(N : ℚ)) * e₂.run x u +
      ((Rat.castHom ℝ) (-(M : ℚ)) * e₂.run x v + (Rat.castHom ℝ) ((M : ℚ) * (N : ℚ))))) =
    (p * q).eval₂ (Rat.castHom ℝ) x
  rw [appendProduct_run_true, hu, hv, MvPolynomial.eval₂_mul]
  simp only [map_neg, map_mul, map_natCast]
  ring

/-- Every rational polynomial can be implemented by finitely many instructions. -/
theorem exists_compiled (hB : 0 ≤ B) (p : MvPolynomial X ℚ) : Nonempty (Compiled B p) := by
  induction p using MvPolynomial.induction_on with
  | C q => exact ⟨constant q⟩
  | add p q hp hq =>
    obtain ⟨c⟩ := hp
    obtain ⟨d⟩ := hq
    exact ⟨c.add d⟩
  | mul_X p i hp =>
    obtain ⟨c⟩ := hp
    exact ⟨mul hB c (coordinate i)⟩

/-- All the registers of a finite family of circuits. -/
abbrev FamilyRegisters {p : I → MvPolynomial X ℚ} (c : ∀ i, Compiled B (p i)) :=
  Σ i, (c i).Registers

instance familyFintype [Fintype I] {p : I → MvPolynomial X ℚ} (c : ∀ i, Compiled B (p i)) :
    Fintype (FamilyRegisters c) := by
  letI (i : I) := (c i).finiteRegisters
  infer_instance

def familyEmbed {p : I → MvPolynomial X ℚ} (c : ∀ i, Compiled B (p i)) (i : I) :
    X ⊕ (c i).Registers → X ⊕ FamilyRegisters c :=
  Sum.map id ((fun j : (c i).Registers ↦ ⟨i, j⟩))

def family {p : I → MvPolynomial X ℚ} (c : ∀ i, Compiled B (p i)) :
    Circuit X (FamilyRegisters c) :=
  ⟨fun i ↦ ((c i.1).code.row i.2).reindex (familyEmbed c i.1),
    fun i ↦ (c i.1).code.intended i.2⟩

@[simp] theorem join_familyEmbed {R : Type*} {p : I → MvPolynomial X ℚ}
    (c : ∀ i, Compiled B (p i)) (x : X → R) (y : FamilyRegisters c → R) (i : I) :
    join x y ∘ familyEmbed c i = join x (y ∘ (fun j : (c i).Registers ↦ ⟨i, j⟩)) := by
  funext j
  cases j <;> rfl

@[simp] theorem family_run {p : I → MvPolynomial X ℚ} (c : ∀ i, Compiled B (p i))
    (x : X → ℝ) (i : I) :
    (family c).run x ∘ (fun j : (c i).Registers ↦ ⟨i, j⟩) = (c i).code.run x := rfl

@[simp] theorem family_eval {p : I → MvPolynomial X ℚ} (c : ∀ i, Compiled B (p i))
    (x : X → ℝ) (y : FamilyRegisters c → ℝ) (i : I) (j : (c i).Registers) :
    (family c).eval x y ⟨i, j⟩ = (c i).code.eval x (y ∘ (fun j : (c i).Registers ↦ ⟨i, j⟩)) j := by
  simp [eval, family]

theorem family_valid [Fintype I] {p : I → MvPolynomial X ℚ} (c : ∀ i, Compiled B (p i)) :
    (family c).Valid B := by
  have hs {x : X → ℝ} {y : FamilyRegisters c → ℝ} {μ : ℝ}
      (h : (family c).Solves x y μ) (i : I) :
      (c i).code.Solves x (y ∘ (fun j : (c i).Registers ↦ ⟨i, j⟩)) μ :=
    fun j ↦ by simpa using h ⟨i, j⟩
  constructor
  · exact fun x hx ⟨i,j⟩ ↦ (c i).valid.intended_interior x hx j
  · intro x hx ⟨i,j⟩
    simpa only [family_eval, family_run] using (c i).valid.intended_clears x hx j
  · choose C hC hbound using fun i ↦ (c i).valid.bounded
    refine ⟨1 + ∑ i, C i, le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (hC i)), ?_⟩
    intro x hx y μ hm h ⟨i,j⟩
    exact (hbound i x hx _ μ hm (hs h i) j).trans
      ((Finset.single_le_sum (fun k _ ↦ zero_le_one.trans (hC k)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one))
  · intro x hx y h
    funext ⟨i,j⟩
    exact congrFun ((c i).valid.unique x hx _ (hs h i)) j

def familyOutput {p : I → MvPolynomial X ℚ} (c : ∀ i, Compiled B (p i)) (i : I) :
    Affine (X ⊕ FamilyRegisters c) := (c i).output.reindex (familyEmbed c i)

theorem family_correct {p : I → MvPolynomial X ℚ} (c : ∀ i, Compiled B (p i))
    {x : X → ℝ} (hx : InBox B x) (i : I) :
    (familyOutput c i).real (join x ((family c).run x)) = (p i).eval₂ (Rat.castHom ℝ) x := by
  simpa [familyOutput, Affine.real] using (c i).correct x hx

end Compiled
end ExactSettlement.Instructions
