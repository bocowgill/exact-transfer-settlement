/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Assembly
public import ExactSettlement.Units
import Mathlib.Tactic

/-! # Price inversion and rational physical bundles -/

@[expose] public section

open scoped BigOperators

namespace ExactSettlement.Simplex

variable {J : Type} [Fintype J]

/-- The inverse price chart, before any change of commodity units. -/
def inversePrices {S : Type*} [Field S] (R : S) (w x : J → S) : Option J → S :=
  fun k ↦ k.elim (1 - ∑ j, w j * (x j - 1) / R) (fun j ↦ w j * (x j - 1) / R)

theorem inversePrices_sum (R : ℝ) (w x : J → ℝ) : ∑ k, inversePrices R w x k = 1 := by
  rw [Fintype.sum_option]
  unfold inversePrices
  simp

theorem coordinate_inversePrices {R : ℝ} (hR : R ≠ 0) {w : J → ℝ} (hw : ∀ j, w j ≠ 0)
    (x : J → ℝ) : coordinates R w (inversePrices R w x) = x := by
  funext j
  change 1 + R / w j * (w j * (x j - 1) / R) = x j
  field_simp [hR, hw j]
  ring

theorem inversePrices_coordinates {R : ℝ} (hR : R ≠ 0) {w : J → ℝ} (hw : ∀ j, w j ≠ 0)
    {p : Option J → ℝ} (hp : ∑ k, p k = 1) : inversePrices R w (coordinates R w p) = p := by
  have h (j : J) : w j * (coordinates R w p j - 1) / R = p (some j) := by
    unfold coordinates
    field_simp [hR, hw j]
    ring
  funext k
  cases k with
  | none =>
    have hsum : p none + ∑ j, p (some j) = 1 := by simpa only [Fintype.sum_option] using hp
    change 1 - ∑ j, w j * (coordinates R w p j - 1) / R = p none
    simp_rw [h]
    linarith
  | some j => exact h j

omit [Fintype J] in
theorem coordinate_ge_one {R : ℝ} (hR : 0 ≤ R) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {p : Option J → ℝ} (hp : ∀ j, 0 ≤ p j) (j : J) : 1 ≤ coordinates R w p j :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg hR (hw j)) (hp (some j)))

theorem inversePrices_nonnegative {R : ℝ} (hR : 0 < R) {w x : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hx : ∀ j, 1 ≤ x j)
    (hcap : ∑ j, w j * (x j - 1) ≤ R) : ∀ k, 0 ≤ inversePrices R w x k := by
  intro k
  cases k with
  | none =>
    change 0 ≤ 1 - ∑ j, w j * (x j - 1) / R
    rw [← Finset.sum_div]
    exact sub_nonneg.mpr ((div_le_iff₀ hR).mpr (by simpa using hcap))
  | some j => exact div_nonneg (mul_nonneg (hw j) (sub_nonneg.mpr (hx j))) hR.le

theorem inversePrices_positive {R : ℝ} (hR : 0 < R) {w x : J → ℝ}
    (hw : ∀ j, 0 < w j) (hx : ∀ j, 1 < x j)
    (hcap : ∑ j, w j * (x j - 1) < R) : ∀ k, 0 < inversePrices R w x k := by
  intro k
  cases k with
  | none =>
    change 0 < 1 - ∑ j, w j * (x j - 1) / R
    rw [← Finset.sum_div]
    exact sub_pos.mpr ((div_lt_iff₀ hR).mpr (by simpa using hcap))
  | some j => exact div_pos (mul_pos (hw j) (sub_pos.mpr (hx j))) hR

theorem inversePrices_cast (R : ℚ) (w x : J → ℚ) (k : Option J) :
    ((inversePrices R w x k : ℚ) : ℝ) =
      inversePrices (R : ℝ) (fun j ↦ w j) (fun j ↦ x j) k := by
  cases k <;> simp [inversePrices, Rat.cast_sum]

/-- Evaluate a rational affine form at the rational simplex vertices. -/
def physicalRat (R : ℚ) (w : J → ℚ) (f : Option J → ℚ) (k : Option J) : ℚ :=
  f none + (∑ j, f (some j)) + k.elim 0 (fun j ↦ R / w j * f (some j))

theorem physicalRat_cast (R : ℚ) (w : J → ℚ) (f : Option J → ℚ) (k : Option J) :
    (physicalRat R w f k : ℝ) = physical (R : ℝ) (fun j ↦ w j) (fun k ↦ f k) k := by
  cases k <;> simp [physicalRat, physical, eval, Rat.cast_sum]

/-- In a positive-price equilibrium, consumption is uniquely determined by minimum demand. -/
theorem equilibrium_eq_minimumDemand {I : Type} [Fintype I]
    {a w : I → Option J → ℝ} {p : Option J → ℝ} {x : I → Option J → ℝ}
    (ha : ∀ i j, 0 < a i j) (hw : ∀ i j, 0 ≤ w i j)
    (hp : ∀ j, 0 < p j) (he : IsEquilibrium a w p x) :
    x = fun i ↦ minimumDemand (a i) (w i) p := by
  funext i j
  exact (he.demand i).eq_minimalBundle_of_price_pos he.price_nonnegative (ha i) (hw i)
    (recipeCost_pos he.price_nonnegative (ha i) ⟨none, hp none⟩) (hp j)

end ExactSettlement.Simplex
