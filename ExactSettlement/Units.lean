/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Exchange
import Mathlib.Tactic

/-!
# Changes of physical units

A fixed positive rational rescaling preserves the real exchange equilibrium after the
inverse price change and normalization. It also preserves whether net trades can settle
in some common lot size.
-/

@[expose] public section

open scoped BigOperators

namespace ExactSettlement

variable {G I : Type*} [Fintype G]

/-- Convert each commodity quantity by its fixed unit multiplier. -/
def changeUnits (s x : G → ℝ) (j : G) : ℝ := s j * x j

theorem value_changeUnits {s p q : G → ℝ} {k : ℝ}
    (hp : ∀ j, q j * s j = k * p j) (x : G → ℝ) :
    value q (changeUnits s x) = k * value p x := by
  unfold value changeUnits
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, hp, mul_assoc]

theorem leontief_changeUnits [Nonempty G] {s : G → ℝ} (hs : ∀ j, s j ≠ 0)
    (a x : G → ℝ) : leontief (changeUnits s a) (changeUnits s x) = leontief a x := by
  unfold leontief changeUnits
  congr 1
  funext j
  rw [mul_div_mul_left _ _ (hs j)]

/-- Real budget maximization is invariant under a change of units and a common positive
price normalization. -/
theorem isDemand_changeUnits [Nonempty G] {s p q a w x : G → ℝ} {k : ℝ}
    (hs : ∀ j, 0 < s j) (hk : 0 < k) (hp : ∀ j, q j * s j = k * p j)
    (h : IsDemand a w p x) :
    IsDemand (changeUnits s a) (changeUnits s w) q (changeUnits s x) := by
  have hv := value_changeUnits hp
  have hu := leontief_changeUnits fun j ↦ (hs j).ne'
  refine ⟨fun j ↦ mul_nonneg (hs j).le (h.nonnegative j), ?_, ?_⟩
  · rw [hv, hv]
    exact mul_le_mul_of_nonneg_left h.affordable hk.le
  · intro y hy hyc
    let y₀ (j : G) := y j / s j
    have he : changeUnits s y₀ = y := by
      funext j
      change s j * (y j / s j) = y j
      rw [mul_comm, div_mul_cancel₀ _ (hs j).ne']
    have hbudget : value p y₀ ≤ value p w := by
      rw [← he, hv, hv] at hyc
      exact (mul_le_mul_iff_right₀ hk).mp hyc
    rw [← he, hu, hu]
    exact h.optimal y₀ (fun j ↦ div_nonneg (hy j) (hs j).le) hbudget

theorem isEquilibrium_changeUnits [Nonempty G] [Fintype I] {s p q : G → ℝ} {k : ℝ}
    {a w x : I → G → ℝ} (hs : ∀ j, 0 < s j) (hk : 0 < k)
    (hp : ∀ j, q j * s j = k * p j) (hq : ∑ j, q j = 1)
    (h : IsEquilibrium a w p x) :
    IsEquilibrium (fun i ↦ changeUnits s (a i)) (fun i ↦ changeUnits s (w i))
      q (fun i ↦ changeUnits s (x i)) := by
  refine ⟨fun j ↦ (mul_nonneg_iff_of_pos_right (hs j)).mp ?_, hq,
    fun i ↦ isDemand_changeUnits hs hk hp (h.demand i), ?_⟩
  · rw [hp]
    exact mul_nonneg hk.le (h.price_nonnegative j)
  · intro j
    simp only [changeUnits, ← Finset.mul_sum, h.clears]

/-- Equilibria before and after a fixed unit change correspond in both directions. -/
theorem isEquilibrium_changeUnits_iff [Nonempty G] [Fintype I] {s p q : G → ℝ} {k : ℝ}
    {a w x : I → G → ℝ} (hs : ∀ j, 0 < s j) (hk : 0 < k)
    (hp : ∀ j, q j * s j = k * p j) (hpsum : ∑ j, p j = 1) (hqsum : ∑ j, q j = 1) :
    IsEquilibrium (fun i ↦ changeUnits s (a i)) (fun i ↦ changeUnits s (w i))
      q (fun i ↦ changeUnits s (x i)) ↔ IsEquilibrium a w p x := by
  refine ⟨fun h ↦ ?_, isEquilibrium_changeUnits hs hk hp hqsum⟩
  have hr (j : G) : p j * (s j)⁻¹ = k⁻¹ * q j := by
    apply (mul_left_cancel₀ hk.ne')
    calc
      _ = (k * p j) * (s j)⁻¹ := by ring
      _ = (q j * s j) * (s j)⁻¹ := by rw [hp]
      _ = q j := by rw [mul_assoc, mul_inv_cancel₀ (hs j).ne', mul_one]
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  have hcancel (v : G → ℝ) : changeUnits (fun j ↦ (s j)⁻¹) (changeUnits s v) = v := by
    funext j
    change (s j)⁻¹ * (s j * v j) = v j
    rw [← mul_assoc, inv_mul_cancel₀ (hs j).ne', one_mul]
  simpa only [hcancel] using
    (isEquilibrium_changeUnits (fun j ↦ inv_pos.mpr (hs j)) (inv_pos.mpr hk) hr hpsum h)

/-- A change by nonzero rational unit multipliers preserves whether a common lot size exists. -/
theorem settlesInLots_changeUnits_iff [Fintype I] {s : G → ℚ} (hs : ∀ j, s j ≠ 0)
    {w x : I → G → ℝ} :
    SettlesInLots (fun i ↦ changeUnits (fun j ↦ s j) (w i))
      (fun i ↦ changeUnits (fun j ↦ s j) (x i)) ↔ SettlesInLots w x := by
  simp only [settlesInLots_iff_rational, changeUnits, ← mul_sub]
  constructor
  · intro h i j
    obtain ⟨r, hr⟩ := h i j
    refine ⟨r / s j, ?_⟩
    rw [Rat.cast_div, hr, mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast hs j)]
  · intro h i j
    obtain ⟨r, hr⟩ := h i j
    exact ⟨s j * r, by rw [Rat.cast_mul, hr]⟩

end ExactSettlement
