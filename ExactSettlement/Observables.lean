/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Scaled
import Mathlib.Tactic

/-! # Welfare and rational recovery from equilibrium consumption -/

@[expose] public section

open scoped BigOperators Classical
open ExactSettlement.Instructions ExactSettlement.Simplex

namespace ExactSettlement.Policy

variable {P A : Type} [Fintype P] [Fintype A]

private theorem eval_add_scaled (f g : Form (Index P A)) (x : Index P A → ℝ) (t : ℝ) :
    eval (fun j ↦ f j + t * g j) x = eval f x + t * eval g x := by
  simp only [eval, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Equilibrium recipe levels separate the fixed top-up from the signed forms. -/
theorem Program.level (c : Program P A) (b : P) {R ε : ℚ} (K : ℕ)
    (hR : 0 < R) (hε : 0 < ε) {t : ℝ}
    (hw : ∀ i j, 0 ≤ c.rawEndowment b R (weights ε) K t i j)
    {p : Good P A → ℝ} {x : Trader c → Good P A → ℝ}
    (he : IsEquilibrium (c.rawRecipeReal R (weights ε)) (c.rawEndowment b R (weights ε) K t) p x)
    (i : Trader c) :
    leontief (c.rawRecipeReal R (weights ε) i) (x i) =
      (K : ℝ) + eval (c.signed b t i) (coordinates R (weights (ε : ℝ)) p) /
        eval (c.realRecipeCoeffs i) (coordinates R (weights (ε : ℝ)) p) := by
  have ha := c.recipe_positive hR (weights_positive hε) i
  have hc := recipeCost_pos he.price_nonnegative ha
    (exists_price_pos he.price_nonnegative he.price_sum)
  rw [(he.demand i).leontief_eq he.price_nonnegative ha (hw i) hc]
  let f := c.realRecipeCoeffs i
  let l := c.signed b t i
  let a := c.rawRecipeReal R (weights ε) i
  let y := physical (R : ℝ) (fun j ↦ ((weights ε j : ℚ) : ℝ)) l
  have hs : value p (toppedEndowment a y K) = value p y + K * value p a := by
    unfold toppedEndowment value
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change value p (toppedEndowment a y K) / value p a = _
  rw [hs, add_div, mul_div_cancel_right₀ _ hc.ne', add_comm]
  unfold a Program.rawRecipeReal y
  rw [value_physical _ _ _ he.price_sum, value_physical _ _ _ he.price_sum, weights_cast]

private theorem eval_const_one (x : Index P A → ℝ) :
    eval (fun k ↦ ((Affine.constant 1 : Affine (Index P A)).coefficients k : ℝ)) x = 1 := by
  rw [Affine.simplex_eval_coefficients]
  simp [Affine.real, Affine.eval]

theorem Program.donor_utility (c : Program P A) (b : P) {R ε : ℚ} (K : ℕ)
    (hR : 0 < R) (hε : 0 < ε) {t : ℝ}
    (hw : ∀ i j, 0 ≤ c.rawEndowment b R (weights ε) K t i j)
    {p : Good P A → ℝ} {x : Trader c → Good P A → ℝ}
    (he : IsEquilibrium (c.rawRecipeReal R (weights ε)) (c.rawEndowment b R (weights ε) K t) p x)
    (hg : (stateOf t R ε p).2.2 g = 2) :
    leontief (c.rawRecipeReal R (weights ε) (donor c)) (x (donor c)) =
      (K : ℝ) + (2 * ((stateOf t R ε p).2.1 b - 5) - t) := by
  rw [c.level b K hR hε hw he]
  let z := coordinates (R : ℝ) (weights (ε : ℝ)) p
  have ha : c.realRecipeCoeffs (donor c) =
      fun j ↦ ((Affine.constant 1 : Affine (Index P A)).coefficients j : ℝ) := rfl
  have hs : c.signed b t (donor c) = fun j ↦
      (((bRead b).scale 2).coefficients j : ℝ) +
        (-t) * ((giftAxis : Affine (Index P A)).coefficients j : ℝ) := by
    funext j
    simp [Program.signed, Program.slope, Program.initialCoeffs, Program.rawInitial]
  rw [ha, eval_const_one, div_one, hs, eval_add_scaled, Affine.simplex_eval_coefficients,
    Affine.simplex_eval_coefficients, eval_giftAxis]
  have hb : ((bRead b).scale 2).real z = 2 * (z (.inl b) - 5) := by
    norm_num [Affine.real, Affine.eval, bRead, sub_eq_add_neg]
  rw [hb]
  change (K : ℝ) + (2 * (z (.inl b) - 5) + (-t) * (z (.inr g) - 1)) =
    (K : ℝ) + (2 * (z (.inl b) - 5) - t)
  have hzg : z (.inr g) = 2 := hg
  rw [hzg]
  change (K : ℝ) + (2 * (z (.inl b) - 5) + (-t) * (2 - 1)) =
    (K : ℝ) + (2 * (z (.inl b) - 5) - t)
  ring

theorem Program.recipient_utility (c : Program P A) (b : P) {R ε : ℚ} (K : ℕ)
    (hR : 0 < R) (hε : 0 < ε) {t : ℝ}
    (hw : ∀ i j, 0 ≤ c.rawEndowment b R (weights ε) K t i j)
    {p : Good P A → ℝ} {x : Trader c → Good P A → ℝ}
    (he : IsEquilibrium (c.rawRecipeReal R (weights ε)) (c.rawEndowment b R (weights ε) K t) p x)
    (hg : (stateOf t R ε p).2.2 g = 2) (hh : (stateOf t R ε p).2.2 h = 3) :
    leontief (c.rawRecipeReal R (weights ε) (recipient c)) (x (recipient c)) =
      (K : ℝ) + (t - 2 * ((stateOf t R ε p).2.1 b - 5)) / 4 := by
  rw [c.level b K hR hε hw he]
  let z := coordinates (R : ℝ) (weights (ε : ℝ)) p
  have ha : c.realRecipeCoeffs (recipient c) =
      fun j ↦ ((recipientRecipe : Affine (Index P A)).coefficients j : ℝ) := rfl
  have hs : c.signed b t (recipient c) = fun j ↦
      (((bRead b).scale (-2)).coefficients j : ℝ) +
        t * ((giftAxis : Affine (Index P A)).coefficients j : ℝ) := by
    funext j
    norm_num [Program.signed, Program.slope, Program.initialCoeffs, Program.rawInitial]
  rw [ha, hs, eval_add_scaled, Affine.simplex_eval_coefficients, Affine.simplex_eval_coefficients,
    Affine.simplex_eval_coefficients, eval_giftAxis, recipientRecipe, eval_recipeAt]
  have hb : ((bRead b).scale (-2)).real z = -2 * (z (.inl b) - 5) := by
    norm_num [Affine.real, Affine.eval, bRead, sub_eq_add_neg]
  rw [hb]
  simp only [ite_true]
  change (K : ℝ) + ((-2) * (z (.inl b) - 5) + t * (z (.inr g) - 1)) / (z (.inr h) + 1) =
    (K : ℝ) + (t - 2 * (z (.inl b) - 5)) / 4
  rw [show z (.inr g) = 2 from hg, show z (.inr h) = 3 from hh]
  ring

/-- A probe's allocation of the reference good recovers the associated primary coordinate. -/
theorem Program.probe_quantity (c : Program P A) (b : P) {R ε : ℚ} (K : ℕ)
    (hR : 0 < R) (hε : 0 < ε) {t : ℝ}
    (hw : ∀ i j, 0 ≤ c.rawEndowment b R (weights ε) K t i j)
    {p : Good P A → ℝ} {x : Trader c → Good P A → ℝ}
    (he : IsEquilibrium (c.rawRecipeReal R (weights ε)) (c.rawEndowment b R (weights ε) K t) p x)
    (hp : 0 < p none) (i : P) :
    x (probe c i) none = (K : ℝ) + (stateOf t R ε p).2.1 i := by
  have ha := c.recipe_positive hR (weights_positive hε) (probe c i)
  have hcost := recipeCost_pos he.price_nonnegative ha ⟨none, hp⟩
  rw [(he.demand _).eq_minimalBundle_of_price_pos he.price_nonnegative ha (hw _) hcost hp,
    ← (he.demand _).leontief_eq he.price_nonnegative ha (hw _) hcost, c.level b K hR hε hw he]
  have hc : c.realRecipeCoeffs (probe c i) =
      fun j ↦ ((Affine.constant 1 : Affine (Index P A)).coefficients j : ℝ) := rfl
  have he' : c.signed b t (probe c i) =
      fun j ↦ ((Affine.coordinate (.inl i) : Affine (Index P A)).coefficients j : ℝ) := by
    funext j
    simp [Program.signed, Program.slope, Program.initialCoeffs, Program.rawInitial]
  rw [hc, eval_const_one, div_one, he', Affine.simplex_eval_coefficients]
  have h1 : c.rawRecipeReal R (weights ε) (probe c i) none = 1 := by
    change physical _ _ (c.realRecipeCoeffs (probe c i)) none = 1
    rw [hc]
    simp only [physical, Option.elim_none, add_zero, eval_const_one]
  rw [h1, mul_one]
  rfl

/-- The rational endowment at a rational gift in the original commodity units. -/
noncomputable def Program.rawEndowmentRat (c : Program P A) (b : P) (R ε : ℚ) (K : ℕ)
    (t : ℚ) (i : Trader c) (j : Good P A) : ℚ :=
  c.rawInitialPhysical b R (weights ε) K i j + t * physicalRat R (weights ε) (c.slope i) j

theorem Program.rawEndowmentRat_cast (c : Program P A) (b : P) (R ε : ℚ) (K : ℕ)
    (t : ℚ) (i : Trader c) (j : Good P A) :
    (c.rawEndowmentRat b R ε K t i j : ℝ) = c.rawEndowment b R (weights ε) K t i j := by
  rw [c.endowment_decompose]
  simp [Program.rawEndowmentRat, physicalRat_cast]

theorem Program.settlement_recovers (c : Program P A) (b : P) {R ε : ℚ} (K : ℕ)
    (hR : 0 < R) (hε : 0 < ε) {t : ℚ}
    (hw : ∀ i j, 0 ≤ c.rawEndowment b R (weights ε) K t i j)
    {p : Good P A → ℝ} {x : Trader c → Good P A → ℝ}
    (he : IsEquilibrium (c.rawRecipeReal R (weights ε)) (c.rawEndowment b R (weights ε) K t) p x)
    (hp : 0 < p none) (hs : SettlesInLots (c.rawEndowment b R (weights ε) K t) x) :
    ∃ a : P → ℚ, (fun i ↦ (a i : ℝ)) = (stateOf t R ε p).2.1 := by
  have hr := settlesInLots_iff_rational.mp hs
  have h (i : P) : ∃ a : ℚ, (a : ℝ) = (stateOf t R ε p).2.1 i := by
    obtain ⟨r, hr⟩ := hr (probe c i) none
    refine ⟨r + c.rawEndowmentRat b R ε K t (probe c i) none - K, ?_⟩
    push_cast
    rw [hr, c.rawEndowmentRat_cast, c.probe_quantity b K hR hε hw he hp i]
    ring
  choose a ha using h
  exact ⟨a, funext ha⟩

/-- Positive rational prices in a rational raw economy give an exactly settleable allocation. -/
theorem Program.settlement_of_rational_price (c : Program P A) (b : P) {R ε : ℚ} (K : ℕ)
    (hR : 0 < R) (hε : 0 < ε) {t : ℚ}
    (hw : ∀ i j, 0 ≤ c.rawEndowment b R (weights ε) K t i j)
    {p : Good P A → ℚ} (hp : ∀ j, 0 < (p j : ℝ)) {x : Trader c → Good P A → ℝ}
    (he : IsEquilibrium (c.rawRecipeReal R (weights ε)) (c.rawEndowment b R (weights ε) K t)
      (fun j ↦ p j) x) : SettlesInLots (c.rawEndowment b R (weights ε) K t) x := by
  rw [equilibrium_eq_minimumDemand (c.recipe_positive hR (weights_positive hε)) hw hp he]
  apply settlesInLots_of_rational
  intro i j
  let w := c.rawEndowmentRat b R ε K t i
  let a := c.rawRecipePhysical R (weights ε) i
  refine ⟨((∑ k, p k * w k) / (∑ k, p k * a k)) * a j - w j, ?_⟩
  simp [minimumDemand, value, Rat.cast_sum, w, a, c.rawEndowmentRat_cast, c.recipe_cast]

end ExactSettlement.Policy
