/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Assembly
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-!
# Rational instructions for exchange

Affine forms are stored in a syntax that can be reindexed when two programs are combined.
Each instruction specifies the sum of the fractions contributed by its households, plus
a fixed offset. Clamping denominators below their economic domain gives a continuous
extension for the boundary argument.
-/

@[expose] public section

open scoped BigOperators
open Set

namespace ExactSettlement.Instructions

/-- An affine form with rational coefficients. -/
inductive Affine (X : Type)
  | constant (c : ℚ)
  | coordinate (j : X)
  | add (f g : Affine X)
  | scale (c : ℚ) (f : Affine X)

namespace Affine

variable {X Y : Type} {R S : Type*} [CommRing R] [CommRing S]

def eval (f : ℚ →+* R) (x : X → R) : Affine X → R
  | .constant c => f c
  | .coordinate j => x j
  | .add a b => eval f x a + eval f x b
  | .scale c a => f c * eval f x a

def reindex (ι : X → Y) : Affine X → Affine Y
  | .constant c => .constant c
  | .coordinate j => .coordinate (ι j)
  | .add a b => .add (reindex ι a) (reindex ι b)
  | .scale c a => .scale c (reindex ι a)

/-- Substitute affine expressions for the coordinates of an affine form. -/
def subst (f : X → Affine Y) : Affine X → Affine Y
  | .constant c => .constant c
  | .coordinate j => f j
  | .add a b => .add (subst f a) (subst f b)
  | .scale c a => .scale c (subst f a)

@[simp] theorem eval_subst (f : ℚ →+* R) (x : Y → R) (ι : X → Affine Y) (a : Affine X) :
    (a.subst ι).eval f x = a.eval f (fun j ↦ (ι j).eval f x) := by
  induction a <;> simp_all [subst, eval]

@[simp] theorem eval_reindex (f : ℚ →+* R) (x : Y → R) (ι : X → Y) (a : Affine X) :
    (a.reindex ι).eval f x = a.eval f (x ∘ ι) := by
  induction a <;> simp_all [reindex, eval, Function.comp_def]

@[simp] theorem map_eval (f : ℚ →+* R) (g : R →+* S) (x : X → R) (a : Affine X) :
    g (a.eval f x) = a.eval (g.comp f) (g ∘ x) := by
  induction a <;> simp_all [eval, Function.comp_def]

noncomputable def real (a : Affine X) (x : X → ℝ) : ℝ :=
  a.eval (Rat.castHom ℝ) x

theorem continuous_real (a : Affine X) : Continuous a.real := by
  induction a with
  | constant _ => exact continuous_const
  | coordinate j => exact continuous_apply j
  | add _ _ ha hb => exact ha.add hb
  | scale c _ ha => exact continuous_const.mul ha

/-- The coefficients of the form, indexed by the constant and the coordinates. -/
noncomputable def coefficients [DecidableEq X] : Affine X → Option X → ℚ
  | .constant c => fun k ↦ k.elim c (fun _ ↦ 0)
  | .coordinate j => fun k ↦ k.elim 0 (fun i ↦ if i = j then 1 else 0)
  | .add a b => fun k ↦ coefficients a k + coefficients b k
  | .scale c a => fun k ↦ c * coefficients a k

theorem eval_coefficients [Fintype X] [DecidableEq X] (a : Affine X)
    (f : ℚ →+* R) (x : X → R) :
    f (a.coefficients none) + ∑ j, f (a.coefficients (some j)) * x j = a.eval f x := by
  induction a with
  | constant c => simp [coefficients, eval]
  | coordinate j =>
    simp [coefficients, eval, apply_ite f, ite_mul, Finset.sum_ite_eq']
  | add a b ha hb =>
    simp only [coefficients, map_add, add_mul, Finset.sum_add_distrib, eval]
    rw [← ha, ← hb]
    ring
  | scale c a ha =>
    simp only [coefficients, map_mul, mul_assoc, ← Finset.mul_sum, ← mul_add, eval, ha]

theorem simplex_eval_coefficients [Fintype X] [DecidableEq X] (a : Affine X) (x : X → ℝ) :
    Simplex.eval (fun j ↦ (a.coefficients j : ℝ)) x = a.real x :=
  a.eval_coefficients (Rat.castHom ℝ) x

end Affine

/-- Each term has denominator either the output coordinate or one plus that coordinate. -/
structure Term (X : Type) where
  numerator : Affine X
  plusOne : Bool

/-- Excess demand after adding the coordinate's fixed offset. -/
structure Row (X : Type) where
  terms : List (Term X)
  offset : ℚ

namespace Row

variable {X Y : Type}

def reindex (f : X → Y) (r : Row X) : Row Y :=
  ⟨r.terms.map (fun t ↦ ⟨t.numerator.reindex f, t.plusOne⟩), r.offset⟩

def subst (f : X → Affine Y) (r : Row X) : Row Y :=
  ⟨r.terms.map (fun t ↦ ⟨t.numerator.subst f, t.plusOne⟩), r.offset⟩

noncomputable def denominator (plusOne : Bool) (u : ℝ) : ℝ :=
  max 1 u + if plusOne then 1 else 0

noncomputable def excess (r : Row X) (x : X → ℝ) (u : ℝ) : ℝ :=
  (r.terms.map fun t ↦ t.numerator.real x / denominator t.plusOne u).sum + (r.offset : ℝ)

@[simp] theorem excess_subst (r : Row X) (x : Y → ℝ) (f : X → Affine Y) (u : ℝ) :
    (r.subst f).excess x u = r.excess (fun j ↦ (f j).real x) u := by
  simp [excess, subst, List.map_map, Function.comp_def, Affine.real]

@[simp] theorem excess_reindex (r : Row X) (x : Y → ℝ) (f : X → Y) (u : ℝ) :
    (r.reindex f).excess x u = r.excess (x ∘ f) u := by
  simp [excess, reindex, List.map_map, Function.comp_def, Affine.real]

theorem continuous_excess (r : Row X) :
    Continuous (fun z : (X → ℝ) × ℝ ↦ r.excess z.1 z.2) := by
  obtain ⟨l, c⟩ := r
  unfold excess
  apply Continuous.add _ continuous_const
  induction l with
  | nil => exact continuous_const
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Continuous.add (Continuous.div ?_ ?_ ?_) ih
    · exact t.numerator.continuous_real.comp continuous_fst
    · unfold denominator
      exact (continuous_const.max continuous_snd).add continuous_const
    · intro z
      unfold denominator
      have h : 0 < max 1 z.2 := (zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _)
      have h' : (0 : ℝ) ≤ if t.plusOne then 1 else 0 := by split <;> norm_num
      exact (add_pos_of_pos_of_nonneg h h').ne'

def affine (a : Affine X) : Row X :=
  ⟨[⟨.add a (.constant 1), true⟩], -1⟩

theorem excess_affine (a : Affine X) (x : X → ℝ) {u : ℝ} (hu : 1 ≤ u) :
    (affine a).excess x u = Gates.affineExcess (a.real x) u := by
  simp [excess, affine, denominator, hu, Gates.affineExcess, Affine.real, Affine.eval]
  field_simp [(by linarith : u + 1 ≠ 0), (by linarith : 1 + u ≠ 0)]
  ring

def productFirst (U z : X) : Row X :=
  ⟨[⟨.coordinate z, false⟩,
    ⟨.scale (-1) (.add (.coordinate z) (.coordinate U)), true⟩], 0⟩

def productSecond (V y : X) : Row X :=
  ⟨[⟨.add (.coordinate V) (.scale (-1) (.coordinate y)), true⟩], 0⟩

theorem excess_productFirst (U z : X) (x : X → ℝ) {u : ℝ} (hu : 1 ≤ u) :
    (productFirst U z).excess x u = Gates.productLeft (x U) u (x z) := by
  simp [excess, productFirst, denominator, hu, Affine.real, Affine.eval, Gates.productLeft,
    sub_eq_add_neg, add_comm u 1]
  ring

theorem excess_productSecond (V y : X) (x : X → ℝ) {u : ℝ} (hu : 1 ≤ u) :
    (productSecond V y).excess x u = Gates.productRight (x V) (x y) u := by
  simp [excess, productSecond, denominator, hu, Affine.real, Affine.eval, Gates.productRight,
    sub_eq_add_neg, add_comm u 1]

end Row

/-- Each coordinate of two joined vectors, with the primary inputs on the left. -/
def join {X Y R : Type*} (x : X → R) (y : Y → R) : X ⊕ Y → R := Sum.elim x y

@[simp] theorem join_inl {X Y R : Type*} (x : X → R) (y : Y → R) (i : X) :
    join x y (.inl i) = x i := rfl
@[simp] theorem join_inr {X Y R : Type*} (x : X → R) (y : Y → R) (i : Y) :
    join x y (.inr i) = y i := rfl

/-- An affine readout has a uniform bound on any bounded coordinate box. -/
theorem affine_bounded {X : Type} (a : Affine X) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X → ℝ, (∀ j, |x j| ≤ B) → |a.real x| ≤ C := by
  induction a with
  | constant c =>
    exact ⟨|(c : ℝ)|, abs_nonneg _, fun _ _ ↦ le_rfl⟩
  | coordinate j => exact ⟨B, hB, fun _ h ↦ h j⟩
  | add _ _ hf hg =>
    obtain ⟨C, hC, hf⟩ := hf
    obtain ⟨D, hD, hg⟩ := hg
    exact ⟨C + D, add_nonneg hC hD, fun x hx ↦
      (abs_add_le _ _).trans (add_le_add (hf x hx) (hg x hx))⟩
  | scale c _ hf =>
    obtain ⟨C, hC, hf⟩ := hf
    refine ⟨|(c : ℝ)| * C, mul_nonneg (abs_nonneg _) hC, fun x hx ↦ ?_⟩
    rw [Affine.real, Affine.eval, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf x hx) (abs_nonneg _)

end ExactSettlement.Instructions
