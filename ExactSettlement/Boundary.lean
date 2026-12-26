/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Gates
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Uniform exclusion of the upper simplex face

This separates the compactness argument in the fixed-market proof from the arithmetic
instructions. The instructions must bound their coordinates uniformly. Their zero-multiplier
limits must then imply a negative primary excess at an active coordinate.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators

namespace ExactSettlement.Boundary

variable {P A : Type*} [Fintype P] [Fintype A]

/-- A gift, the primary coordinates, and the auxiliary coordinates. -/
abbrev State (P A : Type*) := ℝ × (P → ℝ) × (A → ℝ)

/-- Primary capacity used at a state. -/
def primaryUse (s : State P A) : ℝ := ∑ j, (s.2.1 j - 1)

/-- Auxiliary capacity used per unit of the common auxiliary weight. -/
def auxiliaryUse (s : State P A) : ℝ := ∑ j, (s.2.2 j - 1)

/-- Complementarity conditions at a state using all available capacity. -/
structure OnUpperFace (R : ℝ) (F : State P A → P → ℝ) (G : State P A → A → ℝ)
    (ε : ℝ) (s : State P A) (μ : ℝ) : Prop where
  gift : s.1 ∈ Icc 0 1
  primary_ge : ∀ j, 1 ≤ s.2.1 j
  auxiliary_ge : ∀ j, 1 ≤ s.2.2 j
  capacity : primaryUse s + ε * auxiliaryUse s = R
  multiplier_nonneg : 0 ≤ μ
  primary : ∀ j, Gates.SatisfiesMultiplier (s.2.1 j) (F s j) μ
  auxiliary : ∀ j, Gates.SatisfiesMultiplier (s.2.2 j) (G s j) (μ * ε)

omit [Fintype A] in
private theorem primaryUse_continuous : Continuous (primaryUse : State P A → ℝ) := by
  unfold primaryUse
  fun_prop

omit [Fintype P] in
private theorem auxiliaryUse_continuous : Continuous (auxiliaryUse : State P A → ℝ) := by
  unfold auxiliaryUse
  fun_prop

/-- If the auxiliary coordinates are uniformly bounded on the upper face, then sufficiently
small positive auxiliary weights rule it out whenever every possible limit has a negative
primary excess at an active coordinate. This conclusion is uniform over all gifts. -/
theorem exists_upper_face_exclusion {R B : ℝ} (hR : 0 < R) (hB : 1 ≤ B)
    {F : State P A → P → ℝ} {G : State P A → A → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s μ,
      OnUpperFace R F G ε s μ → ∀ j, s.2.2 j ≤ B)
    (hnegative : ∀ s : State P A, s.1 ∈ Icc 0 1 →
      (∀ i, 1 ≤ s.2.1 i) → (∀ j, 1 ≤ s.2.2 j) → primaryUse s = R →
      (∀ j, Gates.SatisfiesMultiplier (s.2.2 j) (G s j) 0) →
      ∃ i, 1 < s.2.1 i ∧ F s i < 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ s μ, ¬OnUpperFace R F G ε s μ := by
  classical
  let Amax := (Fintype.card A : ℝ) * (B - 1)
  have hAmax : 0 ≤ Amax := mul_nonneg (by positivity) (by linarith)
  let c := min 1 (R / (2 * (1 + Amax)))
  have hc : 0 < c := lt_min zero_lt_one (div_pos hR (by positivity))
  let ε (n : ℕ) := c * (1 / ((n : ℝ) + 1))
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεc (n : ℕ) : ε n ≤ c := by
    have h : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa [ε] using mul_le_mul_of_nonneg_left h hc.le
  have hεone (n : ℕ) : ε n ≤ 1 := (hεc n).trans (min_le_left _ _)
  by_contra! hn
  choose e he he' s μ htop using fun n ↦ hn (ε n) (hεpos n)
  have hepos (n : ℕ) : 0 < e n := he n
  have hec (n : ℕ) : e n ≤ c := (he' n).trans (hεc n)
  have heone (n : ℕ) : e n ≤ 1 := (he' n).trans (hεone n)
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using tendsto_const_nhds.mul
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
        (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε0 (fun n ↦ (hepos n).le) he'
  have hAuxUpper (n : ℕ) (j : A) := hbound (e n) (hepos n) (heone n) (s n) (μ n) (htop n) j
  have hAuxNonneg (n : ℕ) : 0 ≤ auxiliaryUse (s n) :=
    Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr ((htop n).auxiliary_ge j)
  have hAuxCap (n : ℕ) : auxiliaryUse (s n) ≤ Amax := by
    unfold auxiliaryUse Amax
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset A))
      fun j _ ↦ sub_le_sub_right (hAuxUpper n j) 1
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  have hCapSmall (n : ℕ) : e n * auxiliaryUse (s n) ≤ R / 2 := by
    have h := mul_le_mul (hec n) (hAuxCap n) (hAuxNonneg n) hc.le
    have h' : c * Amax ≤ R / (2 * (1 + Amax)) * Amax :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hAmax
    refine h.trans (h'.trans ?_)
    have hh : R / (2 * (1 + Amax)) * Amax ≤ R / (2 * (1 + Amax)) * (1 + Amax) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    convert hh using 1
    field_simp [(by linarith : 1 + Amax ≠ 0)]
  have hPrimCap (n : ℕ) : primaryUse (s n) ≤ R := by
    linarith [(htop n).capacity, mul_nonneg (hepos n).le (hAuxNonneg n)]
  have hPrimUpper (n : ℕ) (j : P) : (s n).2.1 j ≤ 1 + R := by
    have hj : (s n).2.1 j - 1 ≤ primaryUse (s n) :=
      Finset.single_le_sum (fun i _ ↦ sub_nonneg.mpr ((htop n).primary_ge i)) (Finset.mem_univ j)
    linarith [hPrimCap n]
  have hactive (n : ℕ) : ∃ i, 1 < (s n).2.1 i := by
    by_contra! h
    have hx (i : P) : (s n).2.1 i = 1 := le_antisymm (h i) ((htop n).primary_ge i)
    have hzero : primaryUse (s n) = 0 := by simp [primaryUse, hx]
    linarith [(htop n).capacity, hCapSmall n]
  let box : Set (State P A) :=
    Icc (0, (fun _ ↦ 1), (fun _ ↦ 1)) (1, (fun _ ↦ 1 + R), (fun _ ↦ B))
  have hsBox (n : ℕ) : s n ∈ box :=
    ⟨⟨(htop n).gift.1, (htop n).primary_ge, (htop n).auxiliary_ge⟩,
      ⟨(htop n).gift.2, hPrimUpper n, hAuxUpper n⟩⟩
  have hcompact : IsCompact box := isCompact_Icc
  have hFc (i : P) : Continuous (fun s ↦ F s i) := (continuous_apply i).comp hF
  have hGc (j : A) : Continuous (fun s ↦ G s j) := (continuous_apply j).comp hG
  choose D hD using fun i : P ↦ ((hcompact.image (hFc i)).bddAbove :
    BddAbove ((fun s ↦ F s i) '' box))
  let Dmax := ∑ i : P, |D i|
  have hDmax : 0 ≤ Dmax := Finset.sum_nonneg fun i _ ↦ abs_nonneg (D i)
  have hμUpper (n : ℕ) : μ n ≤ Dmax := by
    obtain ⟨i, hi⟩ := hactive n
    have heq := ((htop n).primary i).2 hi
    rw [← heq]
    refine (hD i ⟨s n, hsBox n, rfl⟩).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (D j)) (Finset.mem_univ i)
  have hseq (n : ℕ) : (s n, μ n) ∈ box ×ˢ Icc 0 Dmax :=
    ⟨hsBox n, (htop n).multiplier_nonneg, hμUpper n⟩
  obtain ⟨⟨s₀, μ₀⟩, hlim, φ, hφ, hconv⟩ :=
    (hcompact.prod isCompact_Icc).tendsto_subseq hseq
  have hsub := hφ.tendsto_atTop
  have hs0 : Tendsto (fun n ↦ s (φ n)) atTop (𝓝 s₀) :=
    continuous_fst.continuousAt.tendsto.comp hconv
  have hμ0 : Tendsto (fun n ↦ μ (φ n)) atTop (𝓝 μ₀) :=
    continuous_snd.continuousAt.tendsto.comp hconv
  have he0' : Tendsto (fun n ↦ e (φ n)) atTop (𝓝 0) := he0.comp hsub
  have hmule : Tendsto (fun n ↦ μ (φ n) * e (φ n)) atTop (𝓝 0) := by
    simpa using hμ0.mul he0'
  have hcoordP (i : P) : Tendsto (fun n ↦ (s (φ n)).2.1 i) atTop (𝓝 (s₀.2.1 i)) :=
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp hs0
  have hcoordA (j : A) : Tendsto (fun n ↦ (s (φ n)).2.2 j) atTop (𝓝 (s₀.2.2 j)) :=
    ((continuous_apply j).comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hs0
  have hcapacity : primaryUse s₀ = R := by
    have hcap := (primaryUse_continuous.continuousAt.tendsto.comp hs0).add
      (he0'.mul (auxiliaryUse_continuous.continuousAt.tendsto.comp hs0))
    simp only [zero_mul, add_zero] at hcap
    have hconst : Tendsto (fun n ↦ primaryUse (s (φ n)) +
        e (φ n) * auxiliaryUse (s (φ n))) atTop (𝓝 R) := by
      simp only [funext (fun n ↦ (htop (φ n)).capacity), tendsto_const_nhds]
    exact tendsto_nhds_unique hcap hconst
  have haux (j : A) : Gates.SatisfiesMultiplier (s₀.2.2 j) (G s₀ j) 0 := by
    have hg0 := (hGc j).continuousAt.tendsto.comp hs0
    refine ⟨le_of_tendsto_of_tendsto' hg0 hmule (fun n ↦ ((htop (φ n)).auxiliary j).1), ?_⟩
    intro hj
    have ha : ∀ᶠ n in atTop, 1 < (s (φ n)).2.2 j :=
      (hcoordA j).eventually (Ioi_mem_nhds hj)
    exact le_antisymm
      (le_of_tendsto_of_tendsto' hg0 hmule (fun n ↦ ((htop (φ n)).auxiliary j).1))
      (le_of_tendsto_of_tendsto hmule hg0
        (ha.mono fun n hn' ↦ (((htop (φ n)).auxiliary j).2 hn').ge))
  obtain ⟨i, hi, hfneg⟩ := hnegative s₀ ⟨hlim.1.1.1, hlim.1.2.1⟩
    hlim.1.1.2.1 hlim.1.1.2.2 hcapacity haux
  have ha : ∀ᶠ n in atTop, 1 < (s (φ n)).2.1 i :=
    (hcoordP i).eventually (Ioi_mem_nhds hi)
  have hFnonneg : 0 ≤ F s₀ i :=
    ge_of_tendsto ((hFc i).continuousAt.tendsto.comp hs0)
      (ha.mono fun n hn' ↦ by
        change 0 ≤ F (s (φ n)) i
        rw [((htop (φ n)).primary i).2 hn']
        exact (htop (φ n)).multiplier_nonneg)
  exact (not_lt_of_ge hFnonneg) hfneg

end ExactSettlement.Boundary
