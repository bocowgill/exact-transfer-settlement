/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Units
import Mathlib.Tactic

/-! # Normalizing prices after a change of units -/

@[expose] public section

open scoped BigOperators

namespace ExactSettlement

variable {G : Type} [Fintype G]

/-- Normalize a coordinatewise positive rescaling of a price vector. -/
noncomputable def normalizePrice (s p : G → ℝ) (j : G) : ℝ :=
  s j * p j / value s p

theorem value_pos_of_price {s p : G → ℝ} (hs : ∀ j, 0 < s j)
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) : 0 < value s p := by
  have he : value s p = value p s := by simp [value, mul_comm]
  rw [he]
  exact recipeCost_pos hp hs (exists_price_pos hp hsum)

theorem normalizePrice_sum {s p : G → ℝ} (h : value s p ≠ 0) :
    ∑ j, normalizePrice s p j = 1 := by
  unfold normalizePrice
  rw [← Finset.sum_div]
  exact div_self h

theorem normalizePrice_nonneg {s p : G → ℝ} (hs : ∀ j, 0 < s j)
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) (j : G) : 0 ≤ normalizePrice s p j :=
  div_nonneg (mul_nonneg (hs j).le (hp j)) (value_pos_of_price hs hp hsum).le

theorem normalizePrice_positive {s p : G → ℝ} (hs : ∀ j, 0 < s j)
    (hp : ∀ j, 0 < p j) (hsum : ∑ j, p j = 1) (j : G) : 0 < normalizePrice s p j :=
  div_pos (mul_pos (hs j) (hp j)) (value_pos_of_price hs (fun j ↦ (hp j).le) hsum)

/-- Applying the inverse commodity-unit multipliers gives the matching price change. -/
theorem normalizePrice_inverse_mul {s p : G → ℝ} (hs : ∀ j, 0 < s j) (j : G) :
    normalizePrice (fun k ↦ (s k)⁻¹) p j * s j =
      (value (fun k ↦ (s k)⁻¹) p)⁻¹ * p j := by
  unfold normalizePrice
  rw [div_mul_eq_mul_div, mul_comm ((s j)⁻¹) (p j), mul_assoc,
    inv_mul_cancel₀ (hs j).ne', mul_one, div_eq_mul_inv, mul_comm]

/-- Normalizing the definition of prices is forced by the commodity-unit correspondence. -/
theorem normalizePrice_forced {s p q : G → ℝ} {k : ℝ} (hk : 0 < k)
    (hs : ∀ j, 0 < s j) (hq : ∑ j, q j = 1)
    (h : ∀ j, q j * s j = k * p j) :
    q = normalizePrice (fun j ↦ (s j)⁻¹) p := by
  have he (j : G) : q j = k * ((s j)⁻¹ * p j) := by
    apply mul_right_cancel₀ (hs j).ne'
    rw [h]
    field_simp [(hs j).ne']
  have ht : 1 = k * value (fun j ↦ (s j)⁻¹) p := by
    rw [← hq]
    simp_rw [he, ← Finset.mul_sum]
    rfl
  have hn : value (fun j ↦ (s j)⁻¹) p ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at ht
    exact one_ne_zero ht
  funext j
  rw [he, normalizePrice]
  apply (eq_div_iff hn).mpr
  linear_combination (((s j)⁻¹) * p j) * ht.symm

end ExactSettlement
