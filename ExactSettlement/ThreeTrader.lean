/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Exchange
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Exact delivery in a three-trader transfer economy

The endowments and utilities are adapted from Kenju Kamei, *Transfer paradox in a general
equilibrium economy*, Table 1 and Appendix I. Utility maximization allows real bundles at every
gift. The additional settlement question concerns a common denominator for net trades.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace ExactSettlement.ThreeTrader

/-- The iron needed per unit of the numéraire in each trader's recipe. -/
def rate : Fin 3 → ℝ := ![2, 1, 3]

/-- Each recipe requires one unit of numéraire and the specified quantity of iron. -/
def recipe (i : Fin 3) : Fin 2 → ℝ := ![1, rate i]

/-- Trader zero gives trader one `t` units of good zero before trade. -/
def endowment (t : ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![100 - t, 20], ![20 + t, 100], ![0, 80]]

/-- Kamei's utility units, in which the utility of one recipe is `rate i`. -/
noncomputable def utility (i : Fin 3) (x : Fin 2 → ℝ) : ℝ :=
  rate i * leontief (recipe i) x

private theorem rate_pos (i : Fin 3) : 0 < rate i := by
  fin_cases i <;> norm_num [rate]

private theorem recipe_pos (i : Fin 3) (j : Fin 2) : 0 < recipe i j := by
  fin_cases j
  · norm_num [recipe]
  · exact rate_pos i

private theorem endowment_nonneg {t : ℝ} (ht₀ : 0 ≤ t) (ht₂₀ : t < 20)
    (i : Fin 3) (j : Fin 2) : 0 ≤ endowment t i j := by
  fin_cases i <;> fin_cases j <;> norm_num [endowment] <;> linarith

private theorem value_two (p y : Fin 2 → ℝ) : value p y = p 0 * y 0 + p 1 * y 1 := by
  simp [value, Fin.sum_univ_two]

private theorem num_supply (t : ℝ) : (∑ i, endowment t i 0) = 120 := by
  simp [Fin.sum_univ_succ, endowment]
  ring

private theorem iron_supply (t : ℝ) : (∑ i, endowment t i 1) = 200 := by
  norm_num [Fin.sum_univ_succ, endowment]

/-- Normalized prices when one unit of iron costs `r` units of numéraire. -/
noncomputable def price (r : ℝ) : Fin 2 → ℝ := ![1 / (1 + r), r / (1 + r)]

/-- Individual demand for the numéraire at a positive price ratio. -/
noncomputable def numDemand (t r : ℝ) (i : Fin 3) : ℝ :=
  (endowment t i 0 + r * endowment t i 1) / (1 + r * rate i)

/-- The consumption profile at a positive price ratio. -/
noncomputable def allocation (t r : ℝ) (i : Fin 3) (j : Fin 2) : ℝ :=
  numDemand t r i * recipe i j

/-- The quadratic market-clearing equation after removal of the zero-price factor. -/
def clearingPolynomial (t r : ℝ) : ℝ := 100 * r ^ 2 + (3 * t - 80) * r + t - 20

private theorem price_pos {r : ℝ} (hr : 0 < r) (j : Fin 2) : 0 < price r j := by
  fin_cases j <;> simp [price] <;> positivity

private theorem price_sum {r : ℝ} (hr : 0 < r) : ∑ j, price r j = 1 := by
  rw [Fin.sum_univ_two]
  change 1 / (1 + r) + r / (1 + r) = 1
  rw [← add_div, div_self (by positivity)]

private theorem numDemand_eq {p : Fin 2 → ℝ} {r : ℝ} (hp₀ : 0 < p 0)
    (hp₁ : p 1 = r * p 0) (t : ℝ) (i : Fin 3) :
    value p (endowment t i) / value p (recipe i) = numDemand t r i := by
  rw [value_two, value_two, hp₁]
  change (p 0 * endowment t i 0 + (r * p 0) * endowment t i 1) /
    (p 0 * 1 + (r * p 0) * rate i) = numDemand t r i
  unfold numDemand
  rw [show p 0 * endowment t i 0 + (r * p 0) * endowment t i 1 =
      (endowment t i 0 + r * endowment t i 1) * p 0 by ring,
    show p 0 * 1 + (r * p 0) * rate i = (1 + r * rate i) * p 0 by ring,
    mul_div_mul_right _ _ hp₀.ne']

private theorem minimalBundle {r : ℝ} (hr : 0 < r) (t : ℝ) (i : Fin 3) :
    value (price r) (endowment t i) / value (price r) (recipe i) = numDemand t r i := by
  apply numDemand_eq (price_pos hr 0) _ t i
  change r / (1 + r) = r * (1 / (1 + r))
  rw [mul_one_div]

private theorem prices_pos {t : ℝ} (ht₀ : 0 ≤ t) (ht₂₀ : t < 20)
    {p : Fin 2 → ℝ} {x : Fin 3 → Fin 2 → ℝ}
    (h : IsEquilibrium recipe (endowment t) p x) : ∀ j, 0 < p j := by
  have hd (i : Fin 3) (j : Fin 2) :=
    (h.demand i).minimalBundle_le h.price_nonnegative (recipe_pos i)
      (endowment_nonneg ht₀ ht₂₀ i)
      (recipeCost_pos h.price_nonnegative (recipe_pos i)
        (exists_price_pos h.price_nonnegative h.price_sum)) j
  have hs := h.price_sum
  rw [Fin.sum_univ_two] at hs
  intro j
  fin_cases j
  · by_contra! hp
    change p 0 ≤ 0 at hp
    have h₀ : p 0 = 0 := le_antisymm hp (h.price_nonnegative 0)
    have h₁ : p 1 = 1 := by linarith
    have h0 := hd 0 0
    have h1 := hd 1 0
    have h2 := hd 2 0
    simp [value_two, h₀, h₁, recipe, rate, endowment] at h0 h1 h2
    have hclear := h.clears 0
    rw [num_supply] at hclear
    simp [Fin.sum_univ_succ] at hclear
    linarith
  · by_contra! hp
    change p 1 ≤ 0 at hp
    have h₁ : p 1 = 0 := le_antisymm hp (h.price_nonnegative 1)
    have h₀ : p 0 = 1 := by linarith
    have h0 := hd 0 1
    have h1 := hd 1 1
    simp [value_two, h₀, h₁, recipe, rate, endowment] at h0 h1
    have hx := (h.demand 2).nonnegative 1
    have hclear := h.clears 1
    rw [iron_supply] at hclear
    simp [Fin.sum_univ_succ] at hclear
    linarith

private theorem sum_numDemand (t r : ℝ) :
    (∑ i, numDemand t r i) =
      (100 - t + r * 20) / (1 + 2 * r) + (20 + t + r * 100) / (1 + r) +
        (80 * r) / (1 + 3 * r) := by
  simp [Fin.sum_univ_succ, numDemand, endowment, rate]
  ring

private theorem numClears_iff {t r : ℝ} (hr : 0 < r) :
    (∑ i, numDemand t r i) = 120 ↔ clearingPolynomial t r = 0 := by
  have h0 : 1 + 2 * r ≠ 0 := (by positivity : 0 < 1 + 2 * r).ne'
  have h1 : 1 + r ≠ 0 := (by positivity : 0 < 1 + r).ne'
  have h2 : 1 + 3 * r ≠ 0 := (by positivity : 0 < 1 + 3 * r).ne'
  have h :
      ((∑ i, numDemand t r i) - 120) * ((1 + 2 * r) * (1 + r) * (1 + 3 * r)) =
        r * clearingPolynomial t r := by
    rw [sum_numDemand, clearingPolynomial]
    field_simp
    ring
  constructor
  · intro hclear
    rw [hclear, sub_self, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hr.ne'
  · intro hclear
    rw [hclear, mul_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (mul_ne_zero (mul_ne_zero h0 h1) h2))

private theorem sum_ironDemand_of_numClears {t r : ℝ} (hr : 0 < r)
    (hn : (∑ i, numDemand t r i) = 120) : ∑ i, allocation t r i 1 = 200 := by
  have hd (i : Fin 3) :
      numDemand t r i + r * allocation t r i 1 =
        endowment t i 0 + r * endowment t i 1 := by
    have hnz : 1 + r * rate i ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr.le (rate_pos i).le)).ne'
    change numDemand t r i + r * (numDemand t r i * rate i) = _
    rw [show numDemand t r i + r * (numDemand t r i * rate i) =
      numDemand t r i * (1 + r * rate i) by ring, numDemand, div_mul_cancel₀ _ hnz]
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3)) = Finset.univ)
    (fun i _ ↦ hd i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hn, num_supply, iron_supply] at h
  apply (mul_left_cancel₀ hr.ne')
  linarith

/-- Every positive root of the quadratic yields a genuine real competitive equilibrium. -/
theorem equilibrium_of_root {t r : ℝ} (ht₀ : 0 ≤ t) (ht₂₀ : t < 20)
    (hr : 0 < r) (hq : clearingPolynomial t r = 0) :
    IsEquilibrium recipe (endowment t) (price r) (allocation t r) := by
  have hn := (numClears_iff hr).mpr hq
  refine ⟨fun j ↦ (price_pos hr j).le, price_sum hr, ?_, ?_⟩
  · intro i
    have hc := recipeCost_pos (fun j ↦ (price_pos hr j).le) (recipe_pos i)
      ⟨0, price_pos hr 0⟩
    have hd := isDemand_minimalBundle (fun j ↦ (price_pos hr j).le) (recipe_pos i)
      (endowment_nonneg ht₀ ht₂₀ i) hc
    rw [minimalBundle hr t i] at hd
    exact hd
  · intro j
    fin_cases j
    · simpa [allocation, recipe, num_supply] using hn
    · change (∑ i, allocation t r i 1) = ∑ i, endowment t i 1
      rw [iron_supply]
      exact sum_ironDemand_of_numClears hr hn

/-- Every equilibrium has positive prices, with its allocation and ratio described by the
quadratic. The conclusion follows from real budget maximization and clearing. -/
theorem equilibrium_characterization {t : ℝ} (ht₀ : 0 ≤ t) (ht₂₀ : t < 20)
    {p : Fin 2 → ℝ} {x : Fin 3 → Fin 2 → ℝ}
    (h : IsEquilibrium recipe (endowment t) p x) :
    ∃ r, 0 < r ∧ clearingPolynomial t r = 0 ∧ p = price r ∧ x = allocation t r := by
  have hp := prices_pos ht₀ ht₂₀ h
  let r := p 1 / p 0
  have hr : 0 < r := div_pos (hp 1) (hp 0)
  have hp₁ : p 1 = r * p 0 := (div_mul_cancel₀ _ (hp 0).ne').symm
  have hx : x = allocation t r := by
    funext i j
    have hc := recipeCost_pos h.price_nonnegative (recipe_pos i) ⟨0, hp 0⟩
    rw [(h.demand i).eq_minimalBundle_of_price_pos h.price_nonnegative (recipe_pos i)
      (endowment_nonneg ht₀ ht₂₀ i) hc (hp j), numDemand_eq (hp 0) hp₁]
    rfl
  have hnum := h.clears 0
  rw [hx, num_supply] at hnum
  have hq := (numClears_iff hr).mp (by simpa [allocation, recipe] using hnum)
  have hs := h.price_sum
  rw [Fin.sum_univ_two, hp₁] at hs
  have hp₀ : p 0 = 1 / (1 + r) := by
    apply (eq_div_iff (by positivity : 1 + r ≠ 0)).2
    linarith
  refine ⟨r, hr, hq, ?_, hx⟩
  funext j
  fin_cases j
  · exact hp₀
  · change p 1 = r / (1 + r)
    rw [hp₁, hp₀, mul_one_div]

/-- The unique positive price ratio over the admissible range of gifts. -/
noncomputable def equilibriumRatio (t : ℝ) : ℝ :=
  (80 - 3 * t + Real.sqrt ((3 * t - 80) ^ 2 + 400 * (20 - t))) / 200

theorem equilibriumRatio_pos {t : ℝ} (ht : t < 20) : 0 < equilibriumRatio t := by
  unfold equilibriumRatio
  apply div_pos _ (by norm_num)
  linarith [Real.sqrt_nonneg ((3 * t - 80) ^ 2 + 400 * (20 - t))]

theorem clearingPolynomial_equilibriumRatio {t : ℝ} (ht : t < 20) :
    clearingPolynomial t (equilibriumRatio t) = 0 := by
  have hd : 0 ≤ (3 * t - 80) ^ 2 + 400 * (20 - t) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (by linarith))
  unfold clearingPolynomial equilibriumRatio
  nlinarith [Real.sq_sqrt hd]

theorem root_unique {t r s : ℝ} (ht : t < 20) (hr : 0 < r) (hs : 0 < s)
    (hqr : clearingPolynomial t r = 0) (hqs : clearingPolynomial t s = 0) : r = s := by
  have hmul : r * (100 * r + 3 * t - 80) = 20 - t := by
    unfold clearingPolynomial at hqr
    nlinarith
  have hlin : 0 < 100 * r + 3 * t - 80 := by
    by_contra! h
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hr.le h
    linarith
  have hfactor : (r - s) * (100 * (r + s) + 3 * t - 80) = 0 := by
    unfold clearingPolynomial at hqr hqs
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (by linarith))

/-- The normalized equilibrium price and consumption profile are unique for every gift in
`[0,20)`. -/
theorem equilibrium_iff {t : ℝ} (ht₀ : 0 ≤ t) (ht₂₀ : t < 20)
    {p : Fin 2 → ℝ} {x : Fin 3 → Fin 2 → ℝ} :
    IsEquilibrium recipe (endowment t) p x ↔
      p = price (equilibriumRatio t) ∧ x = allocation t (equilibriumRatio t) := by
  constructor
  · intro h
    obtain ⟨r, hr, hq, hp, hx⟩ := equilibrium_characterization ht₀ ht₂₀ h
    rw [root_unique ht₂₀ hr (equilibriumRatio_pos ht₂₀) hq
      (clearingPolynomial_equilibriumRatio ht₂₀)] at hp hx
    exact ⟨hp, hx⟩
  · rintro ⟨rfl, rfl⟩
    exact equilibrium_of_root ht₀ ht₂₀ (equilibriumRatio_pos ht₂₀)
      (clearingPolynomial_equilibriumRatio ht₂₀)

private theorem utility_allocation (t r : ℝ) (i : Fin 3) :
    utility i (allocation t r i) = rate i * numDemand t r i := by
  exact congrArg (rate i * ·) (leontief_recipe (recipe_pos i) (numDemand t r i))

/-- The benchmark allocation is a competitive equilibrium at an iron price ratio of one. -/
theorem zero_equilibrium : IsEquilibrium recipe (endowment 0) (price 1) (allocation 0 1) :=
  equilibrium_of_root (by norm_num) (by norm_num) (by norm_num) (by norm_num [clearingPolynomial])

/-- The unique benchmark utilities of the donor and the recipient are 80 and 60. -/
theorem zero_utility :
    utility 0 (allocation 0 1 0) = 80 ∧ utility 1 (allocation 0 1 1) = 60 := by
  norm_num [utility_allocation, rate, numDemand, endowment]

/-- Every strictly positive admissible gift raises the donor's utility and lowers the
recipient's utility relative to the unique no-gift equilibrium. -/
theorem strict_reversal {t : ℝ} (ht₀ : 0 < t) (ht₂₀ : t < 20)
    {p : Fin 2 → ℝ} {x : Fin 3 → Fin 2 → ℝ}
    (h : IsEquilibrium recipe (endowment t) p x) :
    utility 0 (allocation 0 1 0) < utility 0 (x 0) ∧
      utility 1 (x 1) < utility 1 (allocation 0 1 1) := by
  obtain ⟨r, hr, hq, _, rfl⟩ := equilibrium_characterization ht₀.le ht₂₀ h
  have hr₁ : r < 1 := by
    by_contra! hge
    have h1 := mul_nonneg (sub_nonneg.mpr hge) (by positivity : 0 ≤ 100 * r + 20)
    have h2 := mul_pos ht₀ (by positivity : 0 < 3 * r + 1)
    unfold clearingPolynomial at hq
    nlinarith
  have hgap : t < 40 * (1 - r) := by
    have hEq : t * (1 + 3 * r) = 20 * (1 - r) * (1 + 5 * r) := by
      unfold clearingPolynomial at hq
      nlinarith
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 1 + 3 * r)).mp
    nlinarith [mul_pos (sub_pos.mpr hr₁) (by positivity : 0 < 1 + r)]
  rw [zero_utility.1, zero_utility.2, utility_allocation, utility_allocation]
  change 80 < 2 * ((100 - t + r * 20) / (1 + r * 2)) ∧
    1 * ((20 + t + r * 100) / (1 + r * 1)) < 60
  constructor
  · have hd : 40 < (100 - t + r * 20) / (1 + r * 2) := by
      apply (lt_div_iff₀ (by positivity)).2
      linarith
    linarith
  · rw [one_mul]
    apply (div_lt_iff₀ (by positivity)).2
    linarith

/-- The third trader's numéraire demand recovers the price ratio from a rational lot allocation.
The conclusion applies to every gift, because this trader's endowment does not move. -/
theorem exists_rat_ratio_of_settles {t r : ℝ} (hr : 0 < r)
    (h : SettlesInLots (endowment t) (allocation t r)) : ∃ q : ℚ, (q : ℝ) = r := by
  obtain ⟨N, _, hN⟩ := h
  obtain ⟨k, hk⟩ := hN 2 0
  let q : ℚ := (k : ℚ) / (N : ℚ)
  have hcast : (q : ℝ) = (k : ℝ) / (N : ℝ) := by simp [q]
  have hx : (q : ℝ) = (80 * r) / (1 + 3 * r) := by
    rw [hcast, ← hk]
    change (0 + r * 80) / (1 + r * 3) * 1 - 0 = _
    ring
  have hq : (q : ℝ) = (80 - 3 * (q : ℝ)) * r := by
    have hx' := (eq_div_iff (by positivity : (1 + 3 * r) ≠ 0)).mp hx
    linarith [show (q : ℝ) * (1 + 3 * r) =
      (q : ℝ) + 3 * (q : ℝ) * r by ring]
  have hn : (80 - 3 * (q : ℝ)) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hq
    linarith
  refine ⟨q / (80 - 3 * q), ?_⟩
  push_cast
  exact (div_eq_iff hn).mpr (by simpa [mul_comm] using hq)

/-- Gift 10 has an irrational iron price ratio. -/
theorem equilibriumRatio_ten : equilibriumRatio 10 = (5 + Real.sqrt 65) / 20 := by
  have h₁ : 0 < (5 + Real.sqrt 65) / 20 := by positivity
  apply root_unique (by norm_num : (10 : ℝ) < 20)
    (equilibriumRatio_pos (by norm_num)) h₁ (clearingPolynomial_equilibriumRatio (by norm_num))
  unfold clearingPolynomial
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 65)]

/-- Gift 10 has a real equilibrium and a strict transfer reversal, but no competitive
equilibrium can be settled in any common integer subdivision of the goods. -/
theorem ten_no_exact_settlement {p : Fin 2 → ℝ} {x : Fin 3 → Fin 2 → ℝ}
    (h : IsEquilibrium recipe (endowment 10) p x) : ¬SettlesInLots (endowment 10) x := by
  obtain ⟨_, rfl⟩ := (equilibrium_iff (by norm_num) (by norm_num)).mp h
  intro hs
  obtain ⟨q, hq⟩ := exists_rat_ratio_of_settles (equilibriumRatio_pos (by norm_num)) hs
  rw [equilibriumRatio_ten] at hq
  have hi : Irrational (Real.sqrt 65) := by norm_num
  apply hi
  refine ⟨20 * q - 5, ?_⟩
  push_cast
  linarith

/-- The explicit integer allocation at a gift of 14. -/
def integerAllocation : Fin 3 → Fin 2 → ℤ := ![![48, 96], ![56, 56], ![16, 48]]

/-- At a gift of 14, the iron price ratio is one half and the equilibrium allocation uses
whole units. In particular, this strict reversal can be settled with lot size one. -/
theorem fourteen_exact_settlement :
    IsEquilibrium recipe (endowment 14) (price (1 / 2))
      (fun i j ↦ (integerAllocation i j : ℝ)) ∧
    SettlesInLots (endowment 14) (fun i j ↦ (integerAllocation i j : ℝ)) := by
  have halloc : allocation 14 (1 / 2) = fun i j ↦ (integerAllocation i j : ℝ) := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [allocation, numDemand, endowment, recipe, rate, integerAllocation]
  constructor
  · rw [← halloc]
    exact equilibrium_of_root (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [clearingPolynomial])
  · refine ⟨1, by decide, ?_⟩
    intro i j
    let w : Fin 3 → Fin 2 → ℤ := ![![86, 20], ![34, 100], ![0, 80]]
    refine ⟨integerAllocation i j - w i j, ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [integerAllocation, w, endowment]

private theorem settles_of_rat_ratio (t q : ℚ) :
    SettlesInLots (endowment t) (allocation t q) := by
  apply settlesInLots_of_rational
  let w : Fin 3 → Fin 2 → ℚ := ![![100 - t, 20], ![20 + t, 100], ![0, 80]]
  let k : Fin 3 → ℚ := ![2, 1, 3]
  let a (i : Fin 3) : Fin 2 → ℚ := ![1, k i]
  have hw (i : Fin 3) (j : Fin 2) : (w i j : ℝ) = endowment t i j := by
    fin_cases i <;> fin_cases j <;> norm_num [w, endowment]
  have hk (i : Fin 3) : (k i : ℝ) = rate i := by fin_cases i <;> norm_num [k, rate]
  have ha (i : Fin 3) (j : Fin 2) : (a i j : ℝ) = recipe i j := by
    fin_cases j
    · norm_num [a, recipe]
    · exact hk i
  intro i j
  refine ⟨(w i 0 + q * w i 1) / (1 + q * k i) * a i j - w i j, ?_⟩
  push_cast
  rw [hw, hw, hw, hk, ha]
  rfl

/-- The quadratic discriminant, computed over the rationals for a rational gift. -/
def discriminant (t : ℚ) : ℚ := (3 * t - 80) ^ 2 + 400 * (20 - t)

/-- In the three-trader economy a rational gift is exactly settleable if and only if its
quadratic discriminant is a rational square. This criterion follows from real optimization
and permits unrestricted real supporting prices. -/
theorem exists_settlement_iff_isSquare_discriminant {t : ℚ} (ht₀ : 0 ≤ t) (ht₂₀ : t < 20) :
    (∃ p x, IsEquilibrium recipe (endowment t) p x ∧ SettlesInLots (endowment t) x) ↔
      IsSquare (discriminant t) := by
  have ht₀' : 0 ≤ (t : ℝ) := by exact_mod_cast ht₀
  have ht₂₀' : (t : ℝ) < 20 := by exact_mod_cast ht₂₀
  constructor
  · rintro ⟨p, x, he, hs⟩
    obtain ⟨r, hr, hq, _, rfl⟩ := equilibrium_characterization ht₀' ht₂₀' he
    obtain ⟨q, hq'⟩ := exists_rat_ratio_of_settles hr hs
    rw [← hq'] at hq
    have hqRat : (100 : ℚ) * q ^ 2 + (3 * t - 80) * q + t - 20 = 0 := by
      unfold clearingPolynomial at hq
      exact_mod_cast hq
    refine ⟨200 * q + 3 * t - 80, ?_⟩
    unfold discriminant
    nlinarith
  · rintro ⟨s, hs⟩
    let q := (80 - 3 * t + |s|) / 200
    have sq_discriminant : (|(s : ℝ)|) ^ 2 = ((3 * (t : ℝ) - 80) ^ 2 + 400 * (20 - t)) := by
      rw [sq_abs]
      unfold discriminant at hs
      have hs' : (3 * (t : ℝ) - 80) ^ 2 + 400 * (20 - t) = (s : ℝ) * s := by
        exact_mod_cast hs
      rw [hs', pow_two]
    have hsqrt : Real.sqrt ((3 * (t : ℝ) - 80) ^ 2 + 400 * (20 - t)) = |(s : ℝ)| := by
      rw [← sq_discriminant, Real.sqrt_sq (abs_nonneg _)]
    have hq : equilibriumRatio t = (q : ℝ) := by
      unfold equilibriumRatio q
      push_cast
      rw [hsqrt]
    refine ⟨price (q : ℝ), allocation t q, ?_, settles_of_rat_ratio t q⟩
    rw [← hq]
    exact (equilibrium_iff ht₀' ht₂₀').mpr ⟨rfl, rfl⟩

/-- In every open interval of admissible gifts, some rational gift has an equilibrium
whose net trades can be settled exactly. -/
theorem exists_settleable_gift_between {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ 20)
    (hlt : lo < hi) :
    ∃ t : ℚ, lo < (t : ℝ) ∧ (t : ℝ) < hi ∧
      ∃ p x, IsEquilibrium recipe (endowment t) p x ∧ SettlesInLots (endowment t) x := by
  let t₀ := (lo + hi) / 2
  have hlo₀ : lo < t₀ := by dsimp [t₀]; linarith
  have h₀hi : t₀ < hi := by dsimp [t₀]; linarith
  let r₀ := equilibriumRatio t₀
  have hr₀ : 0 < r₀ := equilibriumRatio_pos (h₀hi.trans_le hhi)
  have hroot := clearingPolynomial_equilibriumRatio (h₀hi.trans_le hhi)
  let gift (r : ℝ) := 20 * (1 - r) * (1 + 5 * r) / (1 + 3 * r)
  have hg₀ : gift r₀ = t₀ := by
    apply (div_eq_iff (by positivity : 1 + 3 * r₀ ≠ 0)).2
    change clearingPolynomial t₀ r₀ = 0 at hroot
    unfold clearingPolynomial at hroot
    nlinarith
  have hcont : ContinuousAt gift r₀ := by
    unfold gift
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    positivity
  have hset : Set.Ioi 0 ∩ gift ⁻¹' Set.Ioo lo hi ∈ 𝓝 r₀ :=
    inter_mem (Ioi_mem_nhds hr₀)
      (hcont.preimage_mem_nhds (Ioo_mem_nhds (hg₀.symm ▸ hlo₀) (hg₀.symm ▸ h₀hi)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hset
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (show r₀ - ε < r₀ + ε by linarith)
  have hqball : (q : ℝ) ∈ Metric.ball r₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hq, hqgift⟩ := hball hqball
  change 0 < (q : ℝ) at hq
  let t : ℚ := 20 * (1 - q) * (1 + 5 * q) / (1 + 3 * q)
  have ht : (t : ℝ) = gift q := by
    unfold t gift
    push_cast
    rfl
  have hqroot : clearingPolynomial (t : ℝ) q = 0 := by
    rw [ht]
    unfold gift clearingPolynomial
    field_simp [(by positivity : 1 + 3 * (q : ℝ) ≠ 0)]
    ring
  have htlo : lo < (t : ℝ) := by rw [ht]; exact hqgift.1
  have hthi : (t : ℝ) < hi := by rw [ht]; exact hqgift.2
  exact ⟨t, htlo, hthi, price q, allocation t q,
    equilibrium_of_root (hlo.trans htlo.le) (hthi.trans_le hhi) hq hqroot,
    settles_of_rat_ratio t q⟩

private theorem nonsquare_in_residue_class (m n : ℤ) (hc : 3 * n + 1 ≠ 0) :
    ¬IsSquare (discriminant ((3 * m + 1 : ℤ) / ((3 * n + 1 : ℤ) : ℚ))) := by
  let a := 3 * m + 1
  let c := 3 * n + 1
  let D := (3 * a - 80 * c) ^ 2 + 400 * (20 * c - a) * c
  have hce : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have heq : (D : ℚ) = (c : ℚ) ^ 2 * discriminant ((a : ℚ) / (c : ℚ)) := by
    unfold D discriminant
    push_cast
    field_simp
  intro h
  change IsSquare (discriminant ((a : ℚ) / (c : ℚ))) at h
  have hD : IsSquare D := by
    apply Rat.isSquare_intCast_iff.mp
    rw [heq]
    exact (show IsSquare ((c : ℚ) ^ 2) from ⟨c, pow_two _⟩).mul h
  obtain ⟨z, hz⟩ := hD
  have hcomp := congrArg (fun z : ℤ ↦ (z : ZMod 3)) hz
  have hcast : (D : ZMod 3) = 2 := by
    unfold D a c
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp only [h3, zero_mul, zero_add]
    decide
  rw [hcast, Int.cast_mul] at hcomp
  have hne : ∀ u : ZMod 3, (2 : ZMod 3) ≠ u * u := by decide
  exact hne _ hcomp

/-- In every open interval of admissible gifts, some rational gift has no exact settlement
at any competitive equilibrium. -/
theorem exists_unsettleable_gift_between {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ 20)
    (hlt : lo < hi) :
    ∃ t : ℚ, lo < (t : ℝ) ∧ (t : ℝ) < hi ∧
      ¬∃ p x, IsEquilibrium recipe (endowment t) p x ∧ SettlesInLots (endowment t) x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (hi - lo))
  have hw : 1 < (n : ℝ) * (hi - lo) := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
  let c : ℤ := 3 * (n : ℤ) + 1
  have hcreal : (c : ℝ) = 3 * (n : ℝ) + 1 := by simp [c]
  have hc : 0 < (c : ℝ) := by rw [hcreal]; positivity
  let L := (lo * (c : ℝ) - 1) / 3
  let U := (hi * (c : ℝ) - 1) / 3
  have hLU : L + 1 < U := by
    unfold L U
    rw [hcreal]
    nlinarith
  let m := ⌊L⌋ + 1
  have hm₀ : L < (m : ℝ) := by
    simp [m]
  have hm₁ : (m : ℝ) < U := by
    have hfloor := Int.floor_le L
    unfold m
    push_cast
    linarith
  let a : ℤ := 3 * m + 1
  let t : ℚ := (a : ℚ) / (c : ℚ)
  have hcast : (t : ℝ) = (a : ℝ) / (c : ℝ) := by simp [t]
  have ht₀ : lo < (t : ℝ) := by
    rw [hcast, lt_div_iff₀ hc]
    unfold a
    push_cast
    unfold L at hm₀
    linarith
  have ht₁ : (t : ℝ) < hi := by
    rw [hcast, div_lt_iff₀ hc]
    unfold a
    push_cast
    unfold U at hm₁
    linarith
  have htq₀ : 0 ≤ t := by exact_mod_cast hlo.trans ht₀.le
  have htq₁ : t < 20 := by exact_mod_cast ht₁.trans_le hhi
  refine ⟨t, ht₀, ht₁, fun h ↦ ?_⟩
  apply nonsquare_in_residue_class m (n : ℤ) (by omega)
  exact (exists_settlement_iff_isSquare_discriminant htq₀ htq₁).mp h

end ExactSettlement.ThreeTrader
