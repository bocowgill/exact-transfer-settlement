/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Local equations for the price-coordinate construction

The affine, product and policy equations from the exact-settlement note are written as
excess demands. The boundary inequalities are recorded explicitly because a zero-price
good is only required to have nonpositive excess demand.
-/

@[expose] public section

namespace ExactSettlement.Gates

/-- A coordinate lying above its lower face is active and must satisfy equality. -/
def SatisfiesMultiplier (u z μ : ℝ) : Prop :=
  z ≤ μ ∧ (1 < u → z = μ)

/-- Excess demand for a shifted affine instruction. -/
noncomputable def affineExcess (L u : ℝ) : ℝ := (L - u) / (1 + u)

/-- An affine instruction above the lower face produces a uniform upper bound. -/
theorem affine_bound {L u μ : ℝ} (hL : 1 ≤ L) (hμ : 0 ≤ μ)
    (h : SatisfiesMultiplier u (affineExcess L u) μ) : u ≤ L := by
  by_cases hactive : 1 < u
  · have hx : 0 ≤ affineExcess L u := (h.2 hactive).symm ▸ hμ
    exact sub_nonneg.mp (by simpa using (le_div_iff₀ (by linarith : 0 < 1 + u)).mp hx)
  · linarith

/-- At a slack upper face, a strictly interior affine evaluation forces the intended value. -/
theorem affine_exact {L u : ℝ} (hL : 1 < L) (hu : 1 ≤ u)
    (h : SatisfiesMultiplier u (affineExcess L u) 0) : u = L := by
  have huL := affine_bound hL.le le_rfl h
  have hLu : L ≤ u :=
    sub_nonpos.mp (by simpa using (div_le_iff₀ (by linarith : 0 < 1 + u)).mp h.1)
  exact le_antisymm huL hLu

/-- The first excess component of the product instruction, expressed as two traders' terms. -/
noncomputable def productLeft (U y z : ℝ) : ℝ := z / y - (z + U) / (1 + y)

/-- The second excess component of the product instruction. -/
noncomputable def productRight (V y z : ℝ) : ℝ := (V - y) / (1 + z)

theorem productLeft_eq {U y z : ℝ} (hy : 1 ≤ y) :
    productLeft U y z = (z - U * y) / (y * (1 + y)) := by
  unfold productLeft
  field_simp [(by linarith : y ≠ 0), (by linarith : 1 + y ≠ 0)]
  ring

/-- Uniform bounds for the two product coordinates, independent of the upper-face
multiplier. The bound only uses bounds on the earlier input coordinates. -/
theorem product_bounded {U V y z μ B : ℝ}
    (hU : 1 ≤ U) (hUB : U ≤ B) (hVB : V ≤ B)
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hμ : 0 ≤ μ)
    (hleft : SatisfiesMultiplier y (productLeft U y z) μ)
    (hright : SatisfiesMultiplier z (productRight V y z) μ) :
    y ≤ B ∧ z ≤ B * B + B * (1 + B) * B := by
  have hB : 1 ≤ B := hU.trans hUB
  by_cases hz' : 1 < z
  · have he := hright.2 hz'
    have hnum : V - y = μ * (1 + z) := (div_eq_iff (by linarith)).mp he
    have hyV : y ≤ V := by linarith [mul_nonneg hμ (by linarith : 0 ≤ 1 + z)]
    have hyB := hyV.trans hVB
    have hμB : μ ≤ B := by
      nlinarith [mul_nonneg hμ (by linarith : 0 ≤ z)]
    have hzμ := (div_le_iff₀ (by positivity : 0 < y * (1 + y))).mp
      (by simpa only [productLeft_eq hy] using hleft.1)
    refine ⟨hyB, ?_⟩
    have hprod : U * y ≤ B * B := by gcongr
    have hmul : μ * (y * (1 + y)) ≤ B * (B * (1 + B)) := by
      gcongr
    nlinarith
  · have hz₁ : z = 1 := le_antisymm (le_of_not_gt hz') hz
    have hy₁ : y = 1 := by
      apply le_antisymm _ hy
      by_contra! hy'
      have he := hleft.2 hy'
      rw [productLeft_eq hy, hz₁] at he
      have hnum := (div_eq_iff (by positivity : y * (1 + y) ≠ 0)).mp he
      nlinarith [mul_nonneg hμ (by positivity : 0 ≤ y * (1 + y)),
        mul_nonneg (sub_nonneg.mpr hU) (by linarith : 0 ≤ y)]
    rw [hy₁, hz₁]
    refine ⟨hB, ?_⟩
    have hBB : 1 ≤ B * B := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (by linarith : 0 ≤ B)]
    linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ B) (by linarith : 0 ≤ 1 + B))
      (by linarith : 0 ≤ B)]

/-- With zero multiplier, the product instruction has just its intended solution whenever
both inputs are strictly above their lower faces. -/
theorem product_exact {U V y z : ℝ} (hU : 1 < U) (hV : 1 < V)
    (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hleft : SatisfiesMultiplier y (productLeft U y z) 0)
    (hright : SatisfiesMultiplier z (productRight V y z) 0) :
    y = V ∧ z = U * V := by
  have hyV : V ≤ y :=
    sub_nonpos.mp (by simpa using (div_le_iff₀ (by linarith : 0 < 1 + z)).mp hright.1)
  have hy' := hV.trans_le hyV
  have he := hleft.2 hy'
  rw [productLeft_eq hy, div_eq_zero_iff] at he
  have hzUy : z = U * y :=
    sub_eq_zero.mp (he.resolve_right (by positivity : y * (1 + y) ≠ 0))
  have hz' : 1 < z := by
    rw [hzUy]
    nlinarith [mul_pos (sub_pos.mpr hU) (by linarith : 0 < y)]
  have hyV' : y = V := by
    have he' := hright.2 hz'
    rw [productRight, div_eq_zero_iff] at he'
    exact (sub_eq_zero.mp (he'.resolve_right (by linarith : 1 + z ≠ 0))).symm
  exact ⟨hyV', by simpa only [hyV'] using hzUy⟩

/-- At the product solution the three traders' level adjustments use no division
in the input values. -/
theorem product_level_adjustments {U V : ℝ} (hV : 1 < V) :
    U * V / V = U ∧ -(U * V + U) / (1 + V) = -U ∧
      (V - V) / (1 + U * V) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact mul_div_cancel_right₀ _ (by linarith)
  · apply (div_eq_iff (by linarith : 1 + V ≠ 0)).2
    ring
  · simp

/-- The two coordinate equations carrying the gift into the polynomial computation. -/
noncomputable def policyLeft (C h k : ℝ) : ℝ := (C - k) / (1 + h)

/-- Excess in the second policy coordinate. -/
noncomputable def policyRight (h k : ℝ) : ℝ := (h - 3) / (1 + k)

theorem policy_bounded {C h k μ : ℝ} (hC₁ : C ≤ 4)
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hμ : 0 ≤ μ)
    (hleft : SatisfiesMultiplier h (policyLeft C h k) μ)
    (hright : SatisfiesMultiplier k (policyRight h k) μ) :
    h ≤ 23 ∧ k ≤ 4 := by
  by_cases hactive : 1 < h
  · have he := hleft.2 hactive
    have heq : C - k = μ * (1 + h) := (div_eq_iff (by linarith)).mp he
    have hkC : k ≤ C := by linarith [mul_nonneg hμ (by linarith : 0 ≤ 1 + h)]
    have hμ4 : μ ≤ 4 := by nlinarith [mul_nonneg hμ (by linarith : 0 ≤ h)]
    have hineq := (div_le_iff₀ (by linarith : 0 < 1 + k)).mp hright.1
    have hprod : μ * (1 + k) ≤ 4 * (1 + 4) := by gcongr; linarith
    exact ⟨by linarith, hkC.trans hC₁⟩
  · have hh₁ : h = 1 := le_antisymm (le_of_not_gt hactive) hh
    have hk₁ : k = 1 := by
      apply le_antisymm _ hk
      by_contra! hk'
      have he := hright.2 hk'
      have heq : h - 3 = μ * (1 + k) := (div_eq_iff (by linarith)).mp he
      linarith [mul_nonneg hμ (by linarith : 0 ≤ 1 + k)]
    simp [hh₁, hk₁]

theorem policy_exact {C h k : ℝ} (hC : 3 ≤ C) (hh : 1 ≤ h)
    (hleft : SatisfiesMultiplier h (policyLeft C h k) 0)
    (hright : SatisfiesMultiplier k (policyRight h k) 0) : h = 3 ∧ k = C := by
  have hkC : C ≤ k :=
    sub_nonpos.mp (by simpa using (div_le_iff₀ (by linarith : 0 < 1 + h)).mp hleft.1)
  have h3 : h = 3 := by
    have he := hright.2 (by linarith : 1 < k)
    have heq : h - 3 = 0 * (1 + k) := (div_eq_iff (by linarith)).mp he
    simpa using sub_eq_zero.mp (by simpa using heq)
  have he' := hleft.2 (by linarith : 1 < h)
  have heq' : C - k = 0 * (1 + h) := (div_eq_iff (by linarith)).mp he'
  exact ⟨h3, (sub_eq_zero.mp (by simpa using heq')).symm⟩

/-- At the intended policy coordinates, donor and recipient levels move in opposite
directions. The coefficients correspond to the different recipe costs in the note. -/
theorem policy_levels (t b : ℝ) :
    (t * ((2 : ℝ) - 1) - 2 * b) / (1 + 3) = (t - 2 * b) / 4 ∧
    (2 * b - t * ((2 : ℝ) - 1)) / 1 = 2 * b - t := by
  constructor <;> ring

end ExactSettlement.Gates
