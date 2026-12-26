/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Exchange
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-!
# Minimum demand and signed endowments

These lemmas formalize the equilibrium test underlying the fixed-market construction in
Sections 4.1–4.2 of the exact-settlement note. Signed vectors describe net demands. A uniform
recipe top-up turns them into positive physical endowments over the whole policy interval.
-/

@[expose] public section

open scoped BigOperators

namespace ExactSettlement

variable {G I : Type*} [Fintype G] [Fintype I]

/-- The minimum bundle reaching the maximum level affordable at positive recipe cost. -/
noncomputable def minimumDemand (a w p : G → ℝ) (j : G) : ℝ :=
  (value p w / value p a) * a j

private theorem value_sub (p x y : G → ℝ) :
    value p (fun j ↦ x j - y j) = value p x - value p y := by
  simp only [value, mul_sub, Finset.sum_sub_distrib]

private theorem value_add (p x y : G → ℝ) :
    value p (fun j ↦ x j + y j) = value p x + value p y := by
  simp only [value, mul_add, Finset.sum_add_distrib]

private theorem value_sum (p : G → ℝ) (x : I → G → ℝ) :
    value p (fun j ↦ ∑ i, x i j) = ∑ i, value p (x i) := by
  simp only [value, Finset.mul_sum]
  exact Finset.sum_comm

private theorem minimumDemand_spends_income {a w p : G → ℝ} (hc : 0 < value p a) :
    value p (minimumDemand a w p) = value p w := by
  unfold minimumDemand
  rw [value_recipe, div_mul_cancel₀ _ hc.ne']

private theorem leontief_mono [Nonempty G] {a x y : G → ℝ} (ha : ∀ j, 0 < a j)
    (h : ∀ j, x j ≤ y j) : leontief a x ≤ leontief a y := by
  unfold leontief
  refine Finset.le_inf' _ _ fun j hj ↦ ?_
  exact (Finset.inf'_le _ hj).trans (div_le_div_of_nonneg_right (h j) (ha j).le)

/-- At fixed normalized prices, an equilibrium allocation exists exactly when the sum of
minimum demands is no greater than aggregate supply of every good. Any surplus is free and
can be assigned to one household. -/
theorem exists_equilibrium_iff_minimumDemand_le [Nonempty G] [Nonempty I]
    {a w : I → G → ℝ} {p : G → ℝ} (ha : ∀ i j, 0 < a i j)
    (hw : ∀ i j, 0 ≤ w i j) (hp : ∀ j, 0 ≤ p j) (hpsum : ∑ j, p j = 1) :
    (∃ x, IsEquilibrium a w p x) ↔
      ∀ j, ∑ i, minimumDemand (a i) (w i) p j ≤ ∑ i, w i j := by
  classical
  have hc (i : I) := recipeCost_pos hp (ha i) (exists_price_pos hp hpsum)
  constructor
  · rintro ⟨x, hx⟩ j
    rw [← hx.clears]
    exact Finset.sum_le_sum fun i _ ↦
      (hx.demand i).minimalBundle_le hp (ha i) (hw i) (hc i) j
  · intro h
    let m (i : I) := minimumDemand (a i) (w i) p
    let surplus (j : G) := (∑ i, w i j) - ∑ i, m i j
    have hsurplus (j : G) : 0 ≤ surplus j := sub_nonneg.mpr (h j)
    have hval : value p surplus = 0 := by
      rw [show surplus = fun j ↦ (∑ i, w i j) - ∑ i, m i j by rfl, value_sub,
        value_sum, value_sum]
      simp only [m, minimumDemand_spends_income (hc _), sub_self]
    let i₀ : I := Classical.choice ‹Nonempty I›
    let x (i : I) (j : G) := m i j + if i = i₀ then surplus j else 0
    have hmin (i : I) : IsDemand (a i) (w i) p (m i) :=
      isDemand_minimalBundle hp (ha i) (hw i) (hc i)
    have hmono (i : I) (j : G) : m i j ≤ x i j := by
      dsimp [x]
      split_ifs
      · exact le_add_of_nonneg_right (hsurplus j)
      · simp
    refine ⟨x, hp, hpsum, ?_, ?_⟩
    · intro i
      refine ⟨fun j ↦ ((hmin i).nonnegative j).trans (hmono i j), ?_, ?_⟩
      · by_cases hi : i = i₀
        · simpa [x, hi, value_add, hval] using (hmin i).affordable
        · simpa [x, hi] using (hmin i).affordable
      · intro y hy hya
        exact ((hmin i).optimal y hy hya).trans (leontief_mono (ha i) (hmono i))
    · intro j
      simp [x, Finset.sum_add_distrib, surplus]

/-- Add a fixed number of units of the household's recipe to the signed endowment. -/
def toppedEndowment (a e : G → ℝ) (K : ℝ) (j : G) : ℝ := e j + K * a j

/-- A fixed positive top-up affects income and recipe purchases equally. The minimal excess
demand is determined by the signed vector alone. -/
theorem minimumDemand_sub_toppedEndowment {a e p : G → ℝ} (hc : 0 < value p a)
    (K : ℝ) (j : G) :
    minimumDemand a (toppedEndowment a e K) p j - toppedEndowment a e K j =
      value p e / value p a * a j - e j := by
  have hcost : value p (toppedEndowment a e K) = value p e + K * value p a := by
    unfold toppedEndowment
    rw [value_add, value_recipe]
  rw [minimumDemand, hcost, add_div, mul_div_cancel_right₀ _ hc.ne']
  unfold toppedEndowment
  ring

/-- One integer top-up suffices for all households, goods and gifts in the unit interval
when the signed endowment is affine in the gift. -/
theorem exists_positive_toppedEndowment (a e₀ e₁ : I → G → ℝ)
    (ha : ∀ i j, 0 < a i j) :
    ∃ K : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i j,
      0 < toppedEndowment (a i) (fun j ↦ e₀ i j + t * e₁ i j) K j := by
  classical
  let M (ij : I × G) := (|e₀ ij.1 ij.2| + |e₁ ij.1 ij.2|) / a ij.1 ij.2
  have hM (ij : I × G) : 0 ≤ M ij :=
    div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (ha _ _).le
  obtain ⟨K, hK⟩ := exists_nat_gt (∑ ij, M ij)
  refine ⟨K, fun t ht₀ ht₁ i j ↦ ?_⟩
  have hsmall : M (i, j) ≤ ∑ ij, M ij :=
    Finset.single_le_sum (fun ij _ ↦ hM ij) (Finset.mem_univ (i, j))
  have htop := (div_lt_iff₀ (ha i j)).mp (hsmall.trans_lt hK)
  have hz : t * e₁ i j + |e₁ i j| ≥ 0 := by
    calc
      0 ≤ (1 - t) * |e₁ i j| := mul_nonneg (sub_nonneg.mpr ht₁) (abs_nonneg _)
      _ = t * (-|e₁ i j|) + |e₁ i j| := by ring
      _ ≤ t * e₁ i j + |e₁ i j| := by gcongr; exact neg_abs_le _
  unfold toppedEndowment
  linarith [neg_abs_le (e₀ i j)]

/-- Equilibrium existence in the topped-up economy is equivalent to nonpositive minimal
aggregate excess demand. The test contains only the signed endowment data. -/
theorem exists_equilibrium_iff_signed_excess_le [Nonempty G] [Nonempty I]
    {a e : I → G → ℝ} {K : I → ℝ} {p : G → ℝ}
    (ha : ∀ i j, 0 < a i j) (hw : ∀ i j, 0 ≤ toppedEndowment (a i) (e i) (K i) j)
    (hp : ∀ j, 0 ≤ p j) (hpsum : ∑ j, p j = 1) :
    (∃ x, IsEquilibrium a (fun i ↦ toppedEndowment (a i) (e i) (K i)) p x) ↔
      ∀ j, (∑ i, (value p (e i) / value p (a i) * a i j - e i j)) ≤ 0 := by
  rw [exists_equilibrium_iff_minimumDemand_le ha hw hp hpsum]
  apply forall_congr'
  intro j
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  have heq (i : I) := minimumDemand_sub_toppedEndowment
    (recipeCost_pos hp (ha i) (exists_price_pos hp hpsum)) (K i) j (e := e i)
  simp only [heq]

end ExactSettlement
