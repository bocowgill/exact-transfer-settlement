/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Households
import Mathlib.Tactic

/-! # One fixed market and its price-coordinate characterization -/

@[expose] public section

noncomputable section

open scoped BigOperators Classical
open Set ExactSettlement.Instructions ExactSettlement.Simplex ExactSettlement.Boundary

namespace ExactSettlement.Policy

variable {P A : Type} [Fintype P] [Fintype A]

/-- Primary weights are one. All auxiliary weights are the same small rational. -/
def weights {R : Type*} [One R] (ε : R) : Index P A → R :=
  join (fun _ ↦ 1) (fun _ ↦ ε)

omit [Fintype P] [Fintype A] in
theorem weights_positive {ε : ℚ} (hε : 0 < ε) (j : Index P A) :
    0 < weights ε j := by
  cases j
  · exact zero_lt_one
  · exact hε

omit [Fintype P] [Fintype A] in
theorem weights_cast (ε : ℚ) :
    (fun j : Index P A ↦ ((weights ε j : ℚ) : ℝ)) = weights (ε : ℝ) := by
  funext j
  cases j
  · change (((1 : ℚ) : ℝ)) = 1
    norm_num
  · rfl

theorem weighted_use (ε : ℝ) (s : State P (Aux A)) :
    (∑ j : Index P A, weights ε j * (join s.2.1 s.2.2 j - 1)) =
      primaryUse s + ε * auxiliaryUse s := by
  rw [Fintype.sum_sum_type]
  change ((∑ j : P, 1 * (s.2.1 j - 1)) + ∑ j : Aux A, ε * (s.2.2 j - 1)) = _
  simp only [one_mul, ← Finset.mul_sum, primaryUse, auxiliaryUse]

def stateOf (t R ε : ℝ) (p : Good P A → ℝ) : State P (Aux A) :=
  ⟨t, coordinates R (weights ε) p ∘ Sum.inl, coordinates R (weights ε) p ∘ Sum.inr⟩

omit [Fintype P] [Fintype A] in
@[simp] theorem stateOf_join (t R ε : ℝ) (p : Good P A → ℝ) :
    join (stateOf t R ε p).2.1 (stateOf t R ε p).2.2 = coordinates R (weights ε) p := by
  funext j
  cases j <;> rfl

theorem stateOf_inverse {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (s : State P (Aux A)) :
    stateOf s.1 R ε (inversePrices R (weights ε) (join s.2.1 s.2.2)) = s := by
  have hw (j : Index P A) : weights ε j ≠ 0 := by
    cases j
    · exact one_ne_zero
    · exact hε.ne'
  unfold stateOf
  rw [coordinate_inversePrices hR.ne' hw]
  rfl

theorem stateOf_strict {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {p : Good P A → ℝ} (hsum : ∑ j, p j = 1)
    {t : ℝ} (hl : ∀ j, 1 < join (stateOf t R ε p).2.1 (stateOf t R ε p).2.2 j)
    (hc : primaryUse (stateOf t R ε p) + ε * auxiliaryUse (stateOf t R ε p) < R) :
    ∀ k, 0 < p k := by
  have hw (j : Index P A) : 0 < weights ε j := by cases j; exact zero_lt_one; exact hε
  rw [← weighted_use] at hc
  simpa only [stateOf_join, inversePrices_coordinates hR.ne' (fun j ↦ (hw j).ne') hsum] using
    inversePrices_positive hR hw hl hc

private theorem physical_linear (R : ℝ) (w : Index P A → ℝ) (l r : Form (Index P A))
    (t : ℝ) (j : Good P A) :
    physical R w (fun k ↦ l k + t * r k) j =
      physical R w l j + t * physical R w r j := by
  cases j <;> simp only [physical, eval, Option.elim_none, Option.elim_some, mul_one, add_zero,
    Finset.sum_add_distrib, ← Finset.mul_sum] <;> ring

/-- The signed direction has physical support solely at the gift good. -/
theorem Program.physical_slope (c : Program P A) (R ε : ℚ) (i : Trader c) (j : Good P A) :
    physical (R : ℝ) (weights (ε : ℝ)) (fun j ↦ (c.slope i j : ℝ)) j =
      (if i = recipient c then 1 else if i = donor c then -1 else 0) *
        (if j = giftGood P A then (R : ℝ) / (ε : ℝ) else 0) := by
  have hag : physical (R : ℝ) (weights (ε : ℝ)) (coordinateTransfer (.inr g)) j =
      if j = giftGood P A then (R : ℝ) / (ε : ℝ) else 0 :=
    by
      by_cases hj : j = giftGood P A <;>
        simpa [weights, giftGood, hj] using
          physical_coordinateTransfer (R : ℝ) (weights (ε : ℝ)) (.inr (g : Aux A)) j
  by_cases hd : i = donor c
  · subst i
    have hne : donor c ≠ recipient c := by simp
    have he : (fun k ↦ (c.slope (donor c) k : ℝ)) =
        fun k ↦ (0 : ℝ) + (-1) * coordinateTransfer (.inr g) k := by
      funext k
      simp [Program.slope, ← giftAxis_coefficients]
    rw [he, physical_linear, hag]
    have hz : physical (R : ℝ) (weights (ε : ℝ)) (fun _ : Good P A ↦ 0) j = 0 := by
      cases j <;> simp [physical, eval]
    rw [hz]
    simp [hne]
  · by_cases hr : i = recipient c
    · have he : (fun k ↦ (c.slope i k : ℝ)) = coordinateTransfer (.inr g) := by
        rw [← giftAxis_coefficients]
        funext k
        simp [Program.slope, hr]
      rw [he, hag]
      simp [hr]
    · have he : (fun k ↦ (c.slope i k : ℝ)) = 0 := by
        funext k
        simp [Program.slope, hd, hr]
      rw [he]
      cases j <;> simp [hd, hr, physical, eval]

theorem Program.endowment_decompose (c : Program P A) (b : P) (R : ℚ)
    (w : Index P A → ℚ) (K : ℕ) (t : ℝ) (i : Trader c) (j : Good P A) :
    c.rawEndowment b R w K t i j =
      (c.rawInitialPhysical b R w K i j : ℝ) +
        t * physical (R : ℝ) (fun j ↦ w j) (fun j ↦ (c.slope i j : ℝ)) j := by
  unfold Program.rawEndowment toppedEndowment Program.signed
  rw [physical_linear]
  simp only [Program.rawInitialPhysical, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
    physicalRat_cast, Program.recipe_cast, Program.rawRecipeReal]
  ring

/-- One fixed integer endowment top-up ensures positive endowments at every policy. -/
theorem Program.exists_topup (c : Program P A) (b : P) {R ε : ℚ}
    (hR : 0 < R) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, 0 < c.rawEndowment b R (weights ε) K t i j := by
  obtain ⟨K, hK⟩ := exists_positive_toppedEndowment
      (c.rawRecipeReal R (weights ε))
      (fun i ↦ physical (R : ℝ) (fun j ↦ ((weights ε j : ℚ) : ℝ))
        (fun j ↦ (c.initialCoeffs b i j : ℝ)))
      (fun i ↦ physical (R : ℝ) (fun j ↦ ((weights ε j : ℚ) : ℝ))
        (fun j ↦ (c.slope i j : ℝ)))
      (c.recipe_positive hR (weights_positive hε))
  refine ⟨K, fun t ht i j ↦ ?_⟩
  have hh := hK t ht.1 ht.2 i j
  unfold Program.rawEndowment Program.signed
  rw [toppedEndowment, physical_linear]
  exact hh

theorem Program.exists_raw_equilibrium_iff (c : Program P A) (b : P) {R ε : ℚ}
    (hR : 0 < R) (hε : 0 < ε) (K : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 1) (he : ∀ i j, 0 ≤ c.rawEndowment b R (weights ε) K t i j)
    {p : Good P A → ℝ} (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) :
    (∃ x, IsEquilibrium (c.rawRecipeReal R (weights ε)) (c.rawEndowment b R (weights ε) K t) p x) ↔
      ∃ μ, FeasibleChart (R : ℝ) c.primary c.auxiliary (ε : ℝ) (stateOf t R ε p) μ := by
  let s : State P (Aux A) := stateOf t R ε p
  let w : Index P A → ℝ := weights (ε : ℝ)
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hw (j : Index P A) : 0 < w j := by
    rw [show w j = ((weights ε j : ℚ) : ℝ) from congrFun (weights_cast ε).symm j]
    exact (Rat.cast_pos.mpr (weights_positive hε j) : 0 < ((weights ε j : ℚ) : ℝ))
  have ha := c.recipe_positive hR (weights_positive hε)
  have heq := exists_equilibrium_iff_physical_excess_le (R : ℝ)
    (fun j ↦ ((weights ε j : ℚ) : ℝ)) c.realRecipeCoeffs (c.signed b t) (fun _ ↦ (K : ℝ))
    hp hsum ha he
  change _ ↔ ∃ μ, FeasibleChart (R : ℝ) c.primary c.auxiliary (ε : ℝ) s μ
  unfold Program.rawRecipeReal Program.rawEndowment
  rw [heq]
  rw [weights_cast]
  let Z := excessForm c.realRecipeCoeffs (c.signed b t) (coordinates R w p)
  have hpos (j : Index P A) : 1 ≤ coordinates R w p j :=
    coordinate_ge_one hR'.le (fun j ↦ (hw j).le) hp j
  have hcoords : join s.2.1 s.2.2 = coordinates R w p := stateOf_join t R ε p
  have hWalras : eval Z (coordinates R w p) = 0 := by
    apply eval_excessForm
    intro i
    have hv := recipeCost_pos hp (ha i) (exists_price_pos hp hsum)
    unfold Program.rawRecipeReal at hv
    rw [weights_cast, value_physical (R : ℝ) w _ hsum] at hv
    exact hv.ne'
  change (∀ k, physical (R : ℝ) w Z k ≤ 0) ↔ _
  rw [physical_excess_le_iff_multiplier hR' hw hp hsum Z hWalras]
  have hcap : (∑ j, w j * (coordinates R w p j - 1)) = primaryUse s + ε * auxiliaryUse s := by
    rw [← hcoords]
    exact weighted_use _ _
  have hle : primaryUse s + ε * auxiliaryUse s ≤ (R : ℝ) := by
    rw [← hcap, ← sub_nonneg]
    rw [coordinate_slack (fun j ↦ hw j) hsum]
    exact mul_nonneg hR'.le (hp none)
  have hZ (i : Index P A) :
      Z (some i) = join (c.primary s) (c.auxiliary s) i := by
    change excessForm c.realRecipeCoeffs (c.signed b t) (coordinates R w p) (some i) = _
    rw [← hcoords]
    have he := c.excess_agrees b s (fun j ↦ hcoords.symm ▸ hpos j) i
    change excessForm c.realRecipeCoeffs (c.signed b t) _ _ = _ at he
    cases i with
    | inl i => simpa [Program.primary] using he
    | inr j => simpa [Program.auxiliary] using he
  rw [hcap]
  constructor
  · rintro ⟨μ, hm, hle', heq', hslack⟩
    refine ⟨μ, ht, fun i ↦ hpos (.inl i), fun j ↦ hpos (.inr j), hle, hm, ?_, ?_, hslack⟩
    · intro i
      exact ⟨by simpa [hZ, w, weights] using hle' (.inl i),
        fun hi ↦ by simpa [hZ, w, weights] using heq' (.inl i) hi⟩
    · intro j
      exact ⟨by simpa [hZ, w, weights] using hle' (.inr j),
        fun hj ↦ by simpa [hZ, w, weights] using heq' (.inr j) hj⟩
  · rintro ⟨μ, hc⟩
    refine ⟨μ, hc.multiplier_nonneg, ?_, ?_, hc.slack⟩
    · intro j
      cases j with
      | inl j => simpa [hZ, w, weights] using (hc.primary j).1
      | inr j => simpa [hZ, w, weights] using (hc.auxiliary j).1
    · intro j hj
      cases j with
      | inl j => simpa [hZ, w, weights] using (hc.primary j).2 hj
      | inr j => simpa [hZ, w, weights] using (hc.auxiliary j).2 hj

end ExactSettlement.Policy
