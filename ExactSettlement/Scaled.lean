/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Market
public import ExactSettlement.Bilateral
public import ExactSettlement.Normalized
import Mathlib.Tactic

/-! # The fixed physical market with unit-sized gifts -/

@[expose] public section

noncomputable section

open scoped BigOperators Classical
open ExactSettlement.Simplex

namespace ExactSettlement.Policy

variable {P A : Type}

def unitScale (R ε : ℚ) (j : Good P A) : ℚ :=
  if j = giftGood P A then ε / R else 1

def scaleReal (R ε : ℚ) (j : Good P A) : ℝ := (unitScale R ε j : ℚ)

theorem scaleReal_pos {R ε : ℚ} (hR : 0 < R) (hε : 0 < ε) (j : Good P A) :
    0 < (scaleReal R ε j) := by
  unfold scaleReal unitScale
  split
  · exact_mod_cast div_pos hε hR
  · norm_num

variable [Fintype P] [Fintype A]

abbrev Program.market (c : Program P A) (b : P) (R ε : ℚ) (K : ℕ) : BilateralMarket where
  Household := Trader c
  Good := Good P A
  households := inferInstance
  goods := inferInstance
  recipe i j := unitScale R ε j * c.rawRecipePhysical R (weights ε) i j
  initial i j := unitScale R ε j * c.rawInitialPhysical b R (weights ε) K i j
  donor := donor c
  recipient := recipient c
  giftGood := giftGood P A
  distinct := by simp

theorem Program.market_recipe (c : Program P A) (b : P) (R ε : ℚ) (K : ℕ) :
    (fun i j ↦ ((c.market b R ε K).recipe i j : ℝ)) =
      fun i ↦ changeUnits (scaleReal R ε) (c.rawRecipeReal R (weights ε) i) := by
  funext i j
  change ((unitScale R ε j * c.rawRecipePhysical R (weights ε) i j : ℚ) : ℝ) = _
  rw [Rat.cast_mul, c.recipe_cast]
  rfl

theorem Program.market_endowment (c : Program P A) (b : P) {R ε : ℚ} (K : ℕ)
    (hR : 0 < R) (hε : 0 < ε) (t : ℝ) :
    (c.market b R ε K).endowment t =
      fun i ↦ changeUnits (scaleReal R ε) (c.rawEndowment b R (weights ε) K t i) := by
  funext i j
  unfold changeUnits
  rw [c.endowment_decompose]
  have hh := c.physical_slope R ε i j
  rw [← weights_cast] at hh
  rw [hh]
  unfold BilateralMarket.endowment
  dsimp only [Program.market]
  rw [Rat.cast_mul]
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hε' : (ε : ℝ) ≠ 0 := by exact_mod_cast hε.ne'
  by_cases hj : j = giftGood P A
  · have hsc : scaleReal R ε j = (ε : ℝ) / (R : ℝ) := by
      simp [scaleReal, unitScale, hj]
    rw [hsc]
    simp only [hj, ite_true, unitScale, Rat.cast_div]
    by_cases hi : i = recipient c
    · simp only [hi, ite_true, one_mul]
      field_simp
    · by_cases hs : i = donor c
      · have hne : donor c ≠ recipient c := (c.market b R ε K).distinct
        simp only [hs, hne, ite_false, ite_true, neg_one_mul]
        field_simp
      · simp [hi, hs]
  · simp [hj, scaleReal, unitScale]

theorem Program.market_recipe_pos (c : Program P A) (b : P) {R ε : ℚ} (K : ℕ)
    (hR : 0 < R) (hε : 0 < ε) (i : Trader c) (j : Good P A) :
    0 < (c.market b R ε K).recipe i j := by
  have h := congrFun (congrFun (c.market_recipe b R ε K) i) j
  have hp : 0 < changeUnits (scaleReal R ε) (c.rawRecipeReal R (weights ε) i) j :=
    mul_pos (scaleReal_pos hR hε j) (c.recipe_positive hR (weights_positive hε) i j)
  rw [← h] at hp
  exact_mod_cast hp

theorem Program.market_eq_iff (c : Program P A) (b : P) {R ε : ℚ} (K : ℕ)
    (hR : 0 < R) (hε : 0 < ε) {t : ℝ} {q : Good P A → ℝ} {y : Trader c → Good P A → ℝ} :
    (c.market b R ε K).equilibrium t q y ↔
      ∃ p x, IsEquilibrium (c.rawRecipeReal R (weights ε)) (c.rawEndowment b R (weights ε) K t)
        p x ∧ q = normalizePrice (fun j ↦ (scaleReal R ε j)⁻¹) p ∧
          y = fun i ↦ changeUnits (scaleReal R ε) (x i) := by
  let s : Good P A → ℝ := scaleReal R ε
  have hs : ∀ j, 0 < s j := scaleReal_pos hR hε
  change IsEquilibrium (fun i j ↦ ((c.market b R ε K).recipe i j : ℝ))
    ((c.market b R ε K).endowment t) q y ↔ _
  rw [c.market_recipe, c.market_endowment b K hR hε]
  constructor
  · intro he
    let p := normalizePrice s q
    let x (i : Trader c) := changeUnits (fun j ↦ (s j)⁻¹) (y i)
    have hv := value_pos_of_price hs he.price_nonnegative he.price_sum
    have hsum := normalizePrice_sum hv.ne'
    have hp (j : Good P A) : p j * (s j)⁻¹ = (value s q)⁻¹ * q j := by
      simpa only [inv_inv] using normalizePrice_inverse_mul (fun j ↦ inv_pos.mpr (hs j)) j
    have hc (v : Good P A → ℝ) : changeUnits (fun j ↦ (s j)⁻¹) (changeUnits s v) = v := by
      funext j
      change (s j)⁻¹ * (s j * v j) = v j
      rw [← mul_assoc, inv_mul_cancel₀ (hs j).ne', one_mul]
    have hraw : IsEquilibrium (c.rawRecipeReal R (weights ε))
        (c.rawEndowment b R (weights ε) K t) p x := by
      have he' := isEquilibrium_changeUnits
        (fun j ↦ inv_pos.mpr (hs j)) (inv_pos.mpr hv) hp hsum he
      change IsEquilibrium
        (fun i ↦ changeUnits (fun j ↦ (s j)⁻¹) (changeUnits s (c.rawRecipeReal R (weights ε) i)))
        (fun i ↦ changeUnits (fun j ↦ (s j)⁻¹)
          (changeUnits s (c.rawEndowment b R (weights ε) K t i)))
        p x at he'
      simpa only [hc] using he'
    refine ⟨p, x, hraw, normalizePrice_forced hv hs he.price_sum (fun j ↦ ?_), ?_⟩
    · change q j * s j = value s q * (s j * q j / value s q)
      rw [mul_comm (value s q), div_mul_cancel₀ _ hv.ne', mul_comm]
    · funext i j
      change y i j = s j * ((s j)⁻¹ * y i j)
      rw [← mul_assoc, mul_inv_cancel₀ (hs j).ne', one_mul]
  · rintro ⟨p, x, he, rfl, rfl⟩
    have hsi (j : Good P A) := inv_pos.mpr (hs j)
    have hv := value_pos_of_price hsi he.price_nonnegative he.price_sum
    exact isEquilibrium_changeUnits hs (inv_pos.mpr hv) (normalizePrice_inverse_mul hs)
      (normalizePrice_sum hv.ne') he

theorem Program.market_settles_iff (c : Program P A) (b : P) {R ε : ℚ} (K : ℕ)
    (hR : 0 < R) (hε : 0 < ε) (t : ℝ) (x : Trader c → Good P A → ℝ) :
    SettlesInLots ((c.market b R ε K).endowment t)
        (fun i ↦ changeUnits (scaleReal R ε) (x i)) ↔
      SettlesInLots (c.rawEndowment b R (weights ε) K t) x := by
  rw [c.market_endowment b K hR hε]
  exact settlesInLots_changeUnits_iff (s := unitScale R ε) (fun j ↦ by
    have hj := (scaleReal_pos hR hε j).ne'
    change ((unitScale R ε j : ℚ) : ℝ) ≠ 0 at hj
    exact_mod_cast hj)

theorem Program.market_utility (c : Program P A) (b : P) {R ε : ℚ} (K : ℕ)
    (hR : 0 < R) (hε : 0 < ε) (i : Trader c) (x : Good P A → ℝ) :
    (c.market b R ε K).utility i (changeUnits (scaleReal R ε) x) =
      leontief (c.rawRecipeReal R (weights ε) i) x := by
  change leontief ((fun i j ↦ ((c.market b R ε K).recipe i j : ℝ)) i) _ = _
  rw [c.market_recipe]
  exact leontief_changeUnits (fun j ↦ (scaleReal_pos hR hε j).ne') _ _

end ExactSettlement.Policy
