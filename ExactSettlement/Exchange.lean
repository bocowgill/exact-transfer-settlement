/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-!
# Finite Leontief exchange and exact settlement

Households optimize over all nonnegative real bundles. Settlement in lots is a separate
restriction on net trades after an equilibrium has been identified.
-/

@[expose] public section

namespace ExactSettlement

open scoped BigOperators

variable {G I : Type*} [Fintype G]

/-- The cost of a bundle, allowing signed quantities for net trades. -/
def value (p x : G → ℝ) : ℝ := ∑ j, p j * x j

/-- Fixed-proportions utility. The recipes used below have all coefficients positive. -/
noncomputable def leontief [Nonempty G] (a x : G → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ x j / a j

/-- Utility maximization over the real budget set at the given prices. -/
structure IsDemand [Nonempty G] (a w p x : G → ℝ) : Prop where
  nonnegative : ∀ j, 0 ≤ x j
  affordable : value p x ≤ value p w
  optimal : ∀ y : G → ℝ, (∀ j, 0 ≤ y j) → value p y ≤ value p w →
    leontief a y ≤ leontief a x

/-- A competitive equilibrium has normalized nonnegative prices, optimizing households and
market clearing. Each row of `a` is a recipe and each row of `w` is an endowment. -/
structure IsEquilibrium [Nonempty G] [Fintype I]
    (a w : I → G → ℝ) (p : G → ℝ) (x : I → G → ℝ) : Prop where
  price_nonnegative : ∀ j, 0 ≤ p j
  price_sum : ∑ j, p j = 1
  demand : ∀ i, IsDemand (a i) (w i) p (x i)
  clears : ∀ j, ∑ i, x i j = ∑ i, w i j

/-- All net trades settle in a common subdivision `1/N` of the commodity units. -/
def SettlesInLots (w x : I → G → ℝ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ i j, ∃ k : ℤ, x i j - w i j = (k : ℝ) / (N : ℝ)

theorem leontief_mul_le [Nonempty G] {a x : G → ℝ}
    (ha : ∀ j, 0 < a j) (j : G) : leontief a x * a j ≤ x j := by
  apply (le_div_iff₀ (ha j)).mp
  exact Finset.inf'_le _ (Finset.mem_univ j)

theorem leontief_recipe [Nonempty G] {a : G → ℝ} (ha : ∀ j, 0 < a j) (s : ℝ) :
    leontief a (fun j ↦ s * a j) = s := by
  unfold leontief
  simp [(ha _).ne']

theorem value_recipe (p a : G → ℝ) (s : ℝ) :
    value p (fun j ↦ s * a j) = s * value p a := by
  unfold value
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem value_mono {p x y : G → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hxy : ∀ j, x j ≤ y j) : value p x ≤ value p y :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hp j)

theorem leontief_le_income_div_cost [Nonempty G] {p a x : G → ℝ}
    (hp : ∀ j, 0 ≤ p j) (ha : ∀ j, 0 < a j) (hc : 0 < value p a) :
    leontief a x ≤ value p x / value p a := by
  apply (le_div_iff₀ hc).2
  rw [← value_recipe]
  exact value_mono hp (leontief_mul_le ha)

theorem recipeCost_pos {p a : G → ℝ} (hp : ∀ j, 0 ≤ p j) (ha : ∀ j, 0 < a j)
    (hj : ∃ j, 0 < p j) : 0 < value p a := by
  obtain ⟨j, hj⟩ := hj
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp j) (ha j).le)
    ⟨j, Finset.mem_univ _, mul_pos hj (ha j)⟩

theorem exists_price_pos {p : G → ℝ} (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) :
    ∃ j, 0 < p j := by
  by_contra! hn
  have hzero (j : G) : p j = 0 := le_antisymm (hn j) (hp j)
  simp [hzero] at hsum

/-- At a positive recipe cost, every optimum reaches the income-to-cost ratio. -/
theorem IsDemand.leontief_eq [Nonempty G] {p a w x : G → ℝ}
    (h : IsDemand a w p x) (hp : ∀ j, 0 ≤ p j) (ha : ∀ j, 0 < a j)
    (hw : ∀ j, 0 ≤ w j) (hc : 0 < value p a) :
    leontief a x = value p w / value p a := by
  let s := value p w / value p a
  have hwvalue : 0 ≤ value p w :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hw j)
  have hs : 0 ≤ s := div_nonneg hwvalue hc.le
  have hspent : value p (fun j ↦ s * a j) = value p w := by
    rw [value_recipe, div_mul_cancel₀ _ hc.ne']
  refine le_antisymm ((leontief_le_income_div_cost hp ha hc).trans ?_) ?_
  · exact div_le_div_of_nonneg_right h.affordable hc.le
  · change s ≤ leontief a x
    rw [← leontief_recipe ha s]
    exact h.optimal _ (fun j ↦ mul_nonneg hs (ha j).le) hspent.le

/-- Every optimum contains the cost-minimizing bundle at the maximum feasible level. -/
theorem IsDemand.minimalBundle_le [Nonempty G] {p a w x : G → ℝ}
    (h : IsDemand a w p x) (hp : ∀ j, 0 ≤ p j) (ha : ∀ j, 0 < a j)
    (hw : ∀ j, 0 ≤ w j) (hc : 0 < value p a) (j : G) :
    (value p w / value p a) * a j ≤ x j := by
  rw [← h.leontief_eq hp ha hw hc]
  exact leontief_mul_le ha j

/-- On each positively priced good, an optimum buys exactly its recipe quantity. -/
theorem IsDemand.eq_minimalBundle_of_price_pos [Nonempty G] {p a w x : G → ℝ}
    (h : IsDemand a w p x) (hp : ∀ j, 0 ≤ p j) (ha : ∀ j, 0 < a j)
    (hw : ∀ j, 0 ≤ w j) (hc : 0 < value p a) {j : G} (hj : 0 < p j) :
    x j = (value p w / value p a) * a j := by
  let s := value p w / value p a
  have hmin := h.minimalBundle_le hp ha hw hc
  apply le_antisymm ?_ (hmin j)
  by_contra! hlt
  have hstrict : value p (fun j ↦ s * a j) < value p x := by
    exact Finset.sum_lt_sum
      (fun k _ ↦ mul_le_mul_of_nonneg_left (hmin k) (hp k))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hj⟩
  rw [value_recipe, div_mul_cancel₀ _ hc.ne'] at hstrict
  exact (not_lt_of_ge h.affordable) hstrict

/-- The cost-minimizing bundle at the maximum feasible level is an optimal demand. -/
theorem isDemand_minimalBundle [Nonempty G] {p a w : G → ℝ}
    (hp : ∀ j, 0 ≤ p j) (ha : ∀ j, 0 < a j) (hw : ∀ j, 0 ≤ w j)
    (hc : 0 < value p a) :
    IsDemand a w p (fun j ↦ (value p w / value p a) * a j) := by
  refine ⟨fun j ↦ mul_nonneg (div_nonneg ?_ hc.le) (ha j).le, ?_, ?_⟩
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hw j)
  · rw [value_recipe, div_mul_cancel₀ _ hc.ne']
  · intro y _ hy
    rw [leontief_recipe ha]
    exact (leontief_le_income_div_cost hp ha hc).trans
      (div_le_div_of_nonneg_right hy hc.le)

/-- Rational net trades on a finite set of coordinates admit a single common lot size. -/
theorem settlesInLots_of_rational [Fintype I] {w x : I → G → ℝ}
    (h : ∀ i j, ∃ q : ℚ, (q : ℝ) = x i j - w i j) : SettlesInLots w x := by
  classical
  choose q hq using h
  let N : ℕ := ∏ ij : I × G, (q ij.1 ij.2).den
  have hN : 0 < N := Finset.prod_pos fun ij _ ↦ (q ij.1 ij.2).den_pos
  refine ⟨N, hN, fun i j ↦ ?_⟩
  obtain ⟨m, hm⟩ : (q i j).den ∣ N :=
    Finset.dvd_prod_of_mem (fun ij : I × G ↦ (q ij.1 ij.2).den) (Finset.mem_univ (i, j))
  have hmpos : 0 < m := by
    have hprod : 0 < (q i j).den * m := hm ▸ hN
    exact Nat.pos_of_mul_pos_left hprod
  refine ⟨(q i j).num * (m : ℤ), ?_⟩
  rw [← hq, Rat.cast_def, hm]
  push_cast
  field_simp [(by exact_mod_cast hmpos.ne' : (m : ℝ) ≠ 0),
    (by exact_mod_cast (q i j).den_ne_zero : ((q i j).den : ℝ) ≠ 0)]

/-- A finite real allocation settles in lots exactly when its net trades are rational. -/
theorem settlesInLots_iff_rational [Fintype I] {w x : I → G → ℝ} :
    SettlesInLots w x ↔ ∀ i j, ∃ q : ℚ, (q : ℝ) = x i j - w i j := by
  refine ⟨?_, settlesInLots_of_rational⟩
  rintro ⟨N, _, h⟩ i j
  obtain ⟨k, hk⟩ := h i j
  exact ⟨(k : ℚ) / (N : ℚ), by simpa using hk.symm⟩

end ExactSettlement
