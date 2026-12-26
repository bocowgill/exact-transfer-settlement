/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Exchange
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Statement of the fixed-market transfer result -/

@[expose] public section

open scoped Classical

namespace ExactSettlement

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
end ExactSettlement
