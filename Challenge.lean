/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Cast.Order

/-!
# A fixed market for an arbitrary rational polynomial

In one finite exchange economy, a donor transfers a variable amount of one good.
Exact delivery means that all net trades lie in one common lot subdivision. For a
strict reversal the donor gains and the recipient loses relative to the no-gift
equilibrium. The set of positive rational gifts at most one admitting an exactly
deliverable reversal is the rational projection of the supplied polynomial.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ExactSettlement

section Exchange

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

end Exchange

/-- A finite Leontief market with fixed rational recipes and one designated bilateral gift. -/
structure BilateralMarket where
  Household : Type
  Good : Type
  households : Fintype Household
  goods : Fintype Good
  recipe : Household → Good → ℚ
  initial : Household → Good → ℚ
  donor : Household
  recipient : Household
  giftGood : Good
  distinct : donor ≠ recipient

namespace BilateralMarket

/-- The gift changes just one good's endowment for its two parties. -/
noncomputable def endowment (m : BilateralMarket) (t : ℝ) (i : m.Household) (j : m.Good) : ℝ :=
  (m.initial i j : ℝ) +
    if j = m.giftGood then (if i = m.recipient then t else if i = m.donor then -t else 0) else 0

/-- Utility in fixed recipe units. -/
noncomputable def utility (m : BilateralMarket) (i : m.Household) (x : m.Good → ℝ) : ℝ :=
  @leontief m.Good m.goods ⟨m.giftGood⟩ (fun j ↦ m.recipe i j) x

/-- Equilibrium requires clearing and utility maximization over real affordable bundles. -/
def equilibrium (m : BilateralMarket) (t : ℝ)
    (p : m.Good → ℝ) (x : m.Household → m.Good → ℝ) : Prop :=
  @IsEquilibrium m.Good m.Household m.goods ⟨m.giftGood⟩ m.households
    (fun i j ↦ m.recipe i j) (m.endowment t) p x

/-- A strong transfer reversal compares the two parties with the no-gift allocation. -/
def reverses (m : BilateralMarket) (base x : m.Household → m.Good → ℝ) : Prop :=
  m.utility m.donor (base m.donor) < m.utility m.donor (x m.donor) ∧
    m.utility m.recipient (x m.recipient) < m.utility m.recipient (base m.recipient)

/-- The pair of utility changes induced by a gift, relative to the no-gift allocation. -/
noncomputable def changes (m : BilateralMarket) (base x : m.Household → m.Good → ℝ) : ℝ × ℝ :=
  (m.utility m.donor (x m.donor) - m.utility m.donor (base m.donor),
   m.utility m.recipient (x m.recipient) - m.utility m.recipient (base m.recipient))

/-- A fixed market implements a rational polynomial along its gift line. The benchmark is unique.
Both welfare directions occur in real equilibria at each positive gift, and the attainable
strict reversal can be delivered in common lots exactly on the polynomial's rational projection. -/
def Implements {J : Type} (m : BilateralMarket) (P : MvPolynomial (Option J) ℚ) : Prop :=
  (∀ i j, 0 < m.recipe i j) ∧
  (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i j, 0 < m.endowment t i j) ∧
  ∃ p₀ x₀, m.equilibrium 0 p₀ x₀ ∧
    (∀ p x, m.equilibrium 0 p x → p = p₀ ∧ x = x₀) ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      (∀ p x, m.equilibrium t p x →
        m.changes x₀ x = (t, -t / 4) ∨ m.changes x₀ x = (-t, t / 4)) ∧
      (∃ p x, m.equilibrium t p x ∧ m.changes x₀ x = (t, -t / 4)) ∧
      (∃ p x, m.equilibrium t p x ∧ m.changes x₀ x = (-t, t / 4))) ∧
    (∀ t : ℚ, 0 < t → t ≤ 1 →
      ((∃ p x, m.equilibrium t p x ∧ m.reverses x₀ x ∧
          SettlesInLots (m.endowment t) x) ↔
        ∃ r : J → ℚ, P.eval₂ (RingHom.id ℚ) (fun i ↦ i.elim t r) = 0))

end BilateralMarket
/-- One finite Leontief exchange economy implements the rational projection of any supplied
polynomial along a single bilateral transfer line. -/
theorem arbitrary_polynomial_fixed_market {n : ℕ} (P : MvPolynomial (Option (Fin n)) ℚ) :
    ∃ m : BilateralMarket, m.Implements P := by sorry

end ExactSettlement
