/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Instructions
import Mathlib.Tactic

/-!
# A polynomial circuit with verified excess-demand instructions

The circuit carries rational polynomials for the intended register values. Extending it by
an affine instruction or a product proves three facts: correct values are interior and
clear the instruction rows, every multiplier solution is uniformly bounded, and at
multiplier zero the register values are uniquely determined.
-/

@[expose] public section

open scoped BigOperators

namespace ExactSettlement.Instructions

variable {X A D : Type}

/-- The two parts of an arithmetic circuit. Each register has one row and an intended value. -/
structure Circuit (X A : Type) where
  row : A → Row (X ⊕ A)
  intended : A → MvPolynomial X ℚ

namespace Circuit

noncomputable def run (c : Circuit X A) (x : X → ℝ) (i : A) : ℝ :=
  (c.intended i).eval₂ (Rat.castHom ℝ) x

noncomputable def eval (c : Circuit X A) (x : X → ℝ) (y : A → ℝ) (i : A) : ℝ :=
  (c.row i).excess (join x y) (y i)

def Solves (c : Circuit X A) (x : X → ℝ) (y : A → ℝ) (μ : ℝ) : Prop :=
  ∀ i, 1 ≤ y i ∧ Gates.SatisfiesMultiplier (y i) (c.eval x y i) μ

def InBox (B : ℝ) (x : X → ℝ) : Prop := ∀ i, |x i| ≤ B

/-- Soundness, uniform bounds, and uniqueness at zero multiplier. -/
structure Valid (B : ℝ) (c : Circuit X A) : Prop where
  intended_interior : ∀ x, InBox B x → ∀ i, 1 < c.run x i
  intended_clears : ∀ x, InBox B x → ∀ i, c.eval x (c.run x) i = 0
  bounded : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, InBox B x → ∀ y μ,
    0 ≤ μ → c.Solves x y μ → ∀ i, y i ≤ C
  unique : ∀ x, InBox B x → ∀ y, c.Solves x y 0 → y = c.run x

theorem Valid.solves_run {B : ℝ} {c : Circuit X A} (h : c.Valid B)
    {x : X → ℝ} (hx : InBox B x) : c.Solves x (c.run x) 0 :=
  fun i ↦ ⟨(h.intended_interior x hx i).le, by
    rw [h.intended_clears x hx i]; exact ⟨le_rfl, fun _ ↦ rfl⟩⟩

theorem run_rat (c : Circuit X A) (x : X → ℚ) (i : A) :
    c.run (fun j ↦ (x j : ℝ)) i = (((c.intended i).eval₂ (RingHom.id ℚ) x : ℚ) : ℝ) := by
  unfold run
  exact (MvPolynomial.hom_eval₂ (c.intended i) (RingHom.id ℚ) (Rat.castHom ℝ) x).symm

theorem continuous_eval (c : Circuit X A) :
    Continuous (fun z : (X → ℝ) × (A → ℝ) ↦ c.eval z.1 z.2) := by
  apply continuous_pi
  intro i
  refine (c.row i).continuous_excess.comp ((continuous_pi fun j ↦ ?_).prodMk ?_)
  · cases j with
    | inl j => exact (continuous_apply j).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd
  · exact (continuous_apply i).comp continuous_snd

def embedLeft : X ⊕ A → X ⊕ (A ⊕ D)
  | .inl i => .inl i
  | .inr i => .inr (.inl i)

def embedRight : X ⊕ D → X ⊕ (A ⊕ D)
  | .inl i => .inl i
  | .inr i => .inr (.inr i)

@[simp] theorem join_embedLeft {R : Type*} (x : X → R) (y : A ⊕ D → R) :
    join x y ∘ embedLeft = join x (y ∘ Sum.inl) := by
  funext j
  cases j <;> rfl

@[simp] theorem join_embedRight {R : Type*} (x : X → R) (y : A ⊕ D → R) :
    join x y ∘ embedRight = join x (y ∘ Sum.inr) := by
  funext j
  cases j <;> rfl

def empty (X : Type) : Circuit X Empty := ⟨Empty.elim, Empty.elim⟩

theorem empty_valid (B : ℝ) : (empty X).Valid B :=
  ⟨fun _ _ i ↦ i.elim, fun _ _ i ↦ i.elim, ⟨1, le_rfl, fun _ _ _ _ _ _ i ↦ i.elim⟩,
    fun _ _ _ _ ↦ funext fun i ↦ i.elim⟩

def parallel (c : Circuit X A) (d : Circuit X D) : Circuit X (A ⊕ D) :=
  ⟨Sum.elim (fun i ↦ (c.row i).reindex embedLeft) (fun i ↦ (d.row i).reindex embedRight),
    Sum.elim c.intended d.intended⟩

@[simp] theorem parallel_run_left (c : Circuit X A) (d : Circuit X D) (x : X → ℝ) :
    (c.parallel d).run x ∘ Sum.inl = c.run x := rfl

@[simp] theorem parallel_run_right (c : Circuit X A) (d : Circuit X D) (x : X → ℝ) :
    (c.parallel d).run x ∘ Sum.inr = d.run x := rfl

@[simp] theorem parallel_eval_left (c : Circuit X A) (d : Circuit X D)
    (x : X → ℝ) (y : A ⊕ D → ℝ) (i : A) :
    (c.parallel d).eval x y (.inl i) = c.eval x (y ∘ Sum.inl) i := by
  simp [eval, parallel]

@[simp] theorem parallel_eval_right (c : Circuit X A) (d : Circuit X D)
    (x : X → ℝ) (y : A ⊕ D → ℝ) (i : D) :
    (c.parallel d).eval x y (.inr i) = d.eval x (y ∘ Sum.inr) i := by
  simp [eval, parallel]

theorem parallel_valid {B : ℝ} {c : Circuit X A} {d : Circuit X D}
    (hc : c.Valid B) (hd : d.Valid B) : (c.parallel d).Valid B := by
  have hsplit {x : X → ℝ} {y : A ⊕ D → ℝ} {m : ℝ}
      (h : (c.parallel d).Solves x y m) :
      c.Solves x (y ∘ Sum.inl) m ∧ d.Solves x (y ∘ Sum.inr) m :=
    ⟨fun i ↦ by simpa using h (.inl i), fun i ↦ by simpa using h (.inr i)⟩
  constructor
  · intro x hx i
    cases i with
    | inl i => exact hc.intended_interior x hx i
    | inr i => exact hd.intended_interior x hx i
  · intro x hx i
    cases i with
    | inl i => simpa only [parallel_eval_left, parallel_run_left] using hc.intended_clears x hx i
    | inr i => simpa only [parallel_eval_right, parallel_run_right] using hd.intended_clears x hx i
  · obtain ⟨C, hC, hCb⟩ := hc.bounded
    obtain ⟨E, _, hEb⟩ := hd.bounded
    refine ⟨max C E, hC.trans (le_max_left _ _), fun x hx y m hm h i ↦ ?_⟩
    cases i with
    | inl i => exact (hCb x hx _ _ hm (hsplit h).1 i).trans (le_max_left _ _)
    | inr i => exact (hEb x hx _ _ hm (hsplit h).2 i).trans (le_max_right _ _)
  · intro x hx y h
    have hl := hc.unique x hx _ (hsplit h).1
    have hr := hd.unique x hx _ (hsplit h).2
    funext i
    cases i with
    | inl i => exact congrFun hl i
    | inr i => exact congrFun hr i

/-- Evaluate an affine form symbolically at the intended register values. -/
noncomputable def read (c : Circuit X A) (a : Affine (X ⊕ A)) : MvPolynomial X ℚ :=
  a.eval MvPolynomial.C (join MvPolynomial.X c.intended)

theorem real_read (c : Circuit X A) (a : Affine (X ⊕ A)) (x : X → ℝ) :
    (c.read a).eval₂ (Rat.castHom ℝ) x = a.real (join x (c.run x)) := by
  let f := MvPolynomial.eval₂Hom (Rat.castHom ℝ) x
  have hf : f.comp MvPolynomial.C = Rat.castHom ℝ := by ext q; simp [f]
  have hx : (f ∘ join MvPolynomial.X c.intended) = join x (c.run x) := by
    funext j
    cases j with
    | inl i => simp [f]
    | inr i => rfl
  change f (a.eval MvPolynomial.C _) = _
  rw [Affine.map_eval, hf, hx]
  rfl

/-- Add one affine register after an existing circuit. -/
noncomputable def appendAffine (c : Circuit X A) (a : Affine (X ⊕ A)) :
    Circuit X (A ⊕ Unit) :=
  ⟨Sum.elim (fun i ↦ (c.row i).reindex embedLeft)
      (fun _ ↦ Row.affine (a.reindex embedLeft)),
    Sum.elim c.intended (fun _ ↦ c.read a)⟩

@[simp] theorem appendAffine_run_left (c : Circuit X A) (a : Affine (X ⊕ A)) (x : X → ℝ) :
    (c.appendAffine a).run x ∘ Sum.inl = c.run x := rfl

@[simp] theorem appendAffine_run_right (c : Circuit X A) (a : Affine (X ⊕ A)) (x : X → ℝ) :
    (c.appendAffine a).run x (.inr ()) = a.real (join x (c.run x)) := c.real_read a x

@[simp] theorem appendAffine_eval_left (c : Circuit X A) (a : Affine (X ⊕ A))
    (x : X → ℝ) (y : A ⊕ Unit → ℝ) (i : A) :
    (c.appendAffine a).eval x y (.inl i) = c.eval x (y ∘ Sum.inl) i := by
  simp [eval, appendAffine]

theorem appendAffine_eval_right (c : Circuit X A) (a : Affine (X ⊕ A))
    (x : X → ℝ) (y : A ⊕ Unit → ℝ) (hy : 1 ≤ y (.inr ())) :
    (c.appendAffine a).eval x y (.inr ()) =
      Gates.affineExcess (a.real (join x (y ∘ Sum.inl))) (y (.inr ())) := by
  change (Row.affine (a.reindex embedLeft)).excess (join x y) _ = _
  rw [Row.excess_affine _ _ hy]
  simp [Affine.real]

theorem appendAffine_valid {B : ℝ} (hB : 0 ≤ B) {c : Circuit X A} (hc : c.Valid B)
    {a : Affine (X ⊕ A)}
    (ha : ∀ x, InBox B x → 1 < a.real (join x (c.run x))) :
    (c.appendAffine a).Valid B := by
  have hold {x : X → ℝ} {y : A ⊕ Unit → ℝ} {m : ℝ}
      (h : (c.appendAffine a).Solves x y m) : c.Solves x (y ∘ Sum.inl) m :=
    fun i ↦ by simpa using h (.inl i)
  constructor
  · intro x hx i
    cases i with
    | inl i => exact hc.intended_interior x hx i
    | inr i => cases i; simpa using ha x hx
  · intro x hx i
    cases i with
    | inl i =>
      simpa only [appendAffine_eval_left, appendAffine_run_left] using hc.intended_clears x hx i
    | inr i =>
      cases i
      rw [appendAffine_eval_right _ _ _ _ (by simpa using (ha x hx).le),
        appendAffine_run_left, appendAffine_run_right]
      simp [Gates.affineExcess]
  · obtain ⟨C, hC, hCb⟩ := hc.bounded
    obtain ⟨E, _, hEb⟩ := affine_bounded a (hB.trans (le_max_left B C))
    refine ⟨max C E, hC.trans (le_max_left _ _), fun x hx y m hm h i ↦ ?_⟩
    have hy := hCb x hx (y ∘ Sum.inl) m hm (hold h)
    cases i with
    | inl i => exact (hy i).trans (le_max_left _ _)
    | inr i =>
      cases i
      let L := a.real (join x (y ∘ Sum.inl))
      have hL : L ≤ E := (le_abs_self L).trans (hEb _ (fun
        | .inl j => (hx j).trans (le_max_left _ _)
        | .inr j => by
          change |y (.inl j)| ≤ max B C
          rw [abs_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (h (.inl j)).1)]
          exact (hy j).trans (le_max_right _ _)))
      have hn := (h (.inr ())).2
      rw [appendAffine_eval_right _ _ _ _ (h (.inr ())).1] at hn
      by_cases hit : 1 < y (.inr ())
      · have hf := hn.2 hit
        have he : L - y (.inr ()) = m * (1 + y (.inr ())) :=
          (div_eq_iff (by linarith)).mp hf
        have hle : y (.inr ()) ≤ L := by
          linarith [mul_nonneg hm (by linarith : 0 ≤ 1 + y (.inr ()))]
        exact hle.trans (hL.trans (le_max_right _ _))
      · exact (le_of_not_gt hit).trans (hC.trans (le_max_left _ _))
  · intro x hx y h
    have hy := hc.unique x hx _ (hold h)
    funext i
    cases i with
    | inl i => exact congrFun hy i
    | inr i =>
      cases i
      have hn := (h (.inr ())).2
      rw [appendAffine_eval_right _ _ _ _ (h (.inr ())).1, hy] at hn
      rw [appendAffine_run_right]
      exact Gates.affine_exact (ha x hx) (h (.inr ())).1 hn

/-- A second block computes the product of two already stored positive registers. -/
noncomputable def appendProduct (c : Circuit X A) (u v : A) : Circuit X (A ⊕ Bool) :=
  ⟨Sum.elim (fun i ↦ (c.row i).reindex embedLeft) (fun b ↦
    if b then Row.productSecond (.inr (.inl v)) (.inr (.inr false))
    else Row.productFirst (.inr (.inl u)) (.inr (.inr true))),
    Sum.elim c.intended (fun b ↦
      if b then c.intended u * c.intended v else c.intended v)⟩

@[simp] theorem appendProduct_run_left (c : Circuit X A) (u v : A) (x : X → ℝ) :
    (c.appendProduct u v).run x ∘ Sum.inl = c.run x := rfl

@[simp] theorem appendProduct_run_false (c : Circuit X A) (u v : A) (x : X → ℝ) :
    (c.appendProduct u v).run x (.inr false) = c.run x v := rfl

@[simp] theorem appendProduct_run_true (c : Circuit X A) (u v : A) (x : X → ℝ) :
    (c.appendProduct u v).run x (.inr true) = c.run x u * c.run x v := by
  simp [run, appendProduct, MvPolynomial.eval₂_mul]

@[simp] theorem appendProduct_eval_left (c : Circuit X A) (u v : A)
    (x : X → ℝ) (y : A ⊕ Bool → ℝ) (i : A) :
    (c.appendProduct u v).eval x y (.inl i) = c.eval x (y ∘ Sum.inl) i := by
  simp [eval, appendProduct]

theorem appendProduct_eval_false (c : Circuit X A) (u v : A)
    (x : X → ℝ) (y : A ⊕ Bool → ℝ) (hy : 1 ≤ y (.inr false)) :
    (c.appendProduct u v).eval x y (.inr false) =
      Gates.productLeft (y (.inl u)) (y (.inr false)) (y (.inr true)) := by
  simp only [eval, appendProduct, Sum.elim_inr, Bool.false_eq_true, ite_false,
    Row.excess_productFirst _ _ _ hy, join_inr]

theorem appendProduct_eval_true (c : Circuit X A) (u v : A)
    (x : X → ℝ) (y : A ⊕ Bool → ℝ) (hy : 1 ≤ y (.inr true)) :
    (c.appendProduct u v).eval x y (.inr true) =
      Gates.productRight (y (.inl v)) (y (.inr false)) (y (.inr true)) := by
  simp only [eval, appendProduct, Sum.elim_inr, ite_true,
    Row.excess_productSecond _ _ _ hy, join_inr]

theorem appendProduct_valid {B : ℝ} {c : Circuit X A} (hc : c.Valid B) (u v : A) :
    (c.appendProduct u v).Valid B := by
  have hold {x : X → ℝ} {y : A ⊕ Bool → ℝ} {m : ℝ}
      (h : (c.appendProduct u v).Solves x y m) : c.Solves x (y ∘ Sum.inl) m :=
    fun i ↦ by simpa using h (.inl i)
  have hnew {x : X → ℝ} {y : A ⊕ Bool → ℝ} {m : ℝ}
      (h : (c.appendProduct u v).Solves x y m) :
      Gates.SatisfiesMultiplier (y (.inr false))
        (Gates.productLeft (y (.inl u)) (y (.inr false)) (y (.inr true))) m ∧
      Gates.SatisfiesMultiplier (y (.inr true))
        (Gates.productRight (y (.inl v)) (y (.inr false)) (y (.inr true))) m := by
    exact ⟨by simpa only [appendProduct_eval_false _ _ _ _ _ (h (.inr false)).1] using
      (h (.inr false)).2, by simpa only [appendProduct_eval_true _ _ _ _ _ (h (.inr true)).1]
        using (h (.inr true)).2⟩
  have hp {x : X → ℝ} (hx : InBox B x) : 1 < c.run x u * c.run x v := by
    have hU := hc.intended_interior x hx u
    have hV := hc.intended_interior x hx v
    nlinarith [mul_pos (sub_pos.mpr hU) (sub_pos.mpr hV)]
  constructor
  · intro x hx i
    cases i with
    | inl i => exact hc.intended_interior x hx i
    | inr b =>
      cases b
      · exact hc.intended_interior x hx v
      · rw [appendProduct_run_true]; exact hp hx
  · intro x hx i
    cases i with
    | inl i =>
      simpa only [appendProduct_eval_left, appendProduct_run_left] using hc.intended_clears x hx i
    | inr b =>
      cases b
      · rw [appendProduct_eval_false _ _ _ _ _ (hc.intended_interior x hx v).le,
          appendProduct_run_false, appendProduct_run_true]
        change Gates.productLeft (c.run x u) (c.run x v) (c.run x u * c.run x v) = 0
        rw [Gates.productLeft_eq (hc.intended_interior x hx v).le, sub_self, zero_div]
      · rw [appendProduct_eval_true _ _ _ _ _ (by simpa using (hp hx).le)]
        change Gates.productRight (c.run x v) (c.run x v) _ = 0
        simp [Gates.productRight]
  · obtain ⟨C, hC, hCb⟩ := hc.bounded
    let E := C * C + C * (1 + C) * C
    refine ⟨max C E, hC.trans (le_max_left _ _), fun x hx y m hm h i ↦ ?_⟩
    have hy := hCb x hx (y ∘ Sum.inl) m hm (hold h)
    cases i with
    | inl i => exact (hy i).trans (le_max_left _ _)
    | inr b =>
      have hh := Gates.product_bounded (h (.inl u)).1 (hy u) (hy v)
        (h (.inr false)).1 (h (.inr true)).1 hm (hnew h).1 (hnew h).2
      cases b
      · exact hh.1.trans (le_max_left _ _)
      · exact hh.2.trans (le_max_right _ _)
  · intro x hx y h
    have hy := hc.unique x hx _ (hold h)
    have hu (i : A) : y (.inl i) = c.run x i := congrFun hy i
    have he := Gates.product_exact (by rw [hu]; exact hc.intended_interior x hx u)
      (by rw [hu]; exact hc.intended_interior x hx v) (h (.inr false)).1
      (h (.inr true)).1 (hnew h).1 (hnew h).2
    funext i
    cases i with
    | inl i => exact hu i
    | inr b =>
      cases b
      · simpa only [hu, appendProduct_run_false] using he.1
      · simpa only [hu, appendProduct_run_true] using he.2

end Circuit
end ExactSettlement.Instructions
