/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Encoding
public import ExactSettlement.Observables
import Mathlib.Tactic

/-!
# A fixed market for an arbitrary rational polynomial

The construction fixes the households, their Leontief recipes, their initial holdings, and
the gift good before the gift amount varies. Supporting prices in the settlement criterion
are unrestricted real prices.
-/

@[expose] public section

open scoped BigOperators Classical
open Set ExactSettlement.Instructions ExactSettlement.Instructions.Circuit
open ExactSettlement.Boundary ExactSettlement.Simplex ExactSettlement.Policy

namespace ExactSettlement

/-- One finite Leontief exchange economy implements the rational projection of any supplied
polynomial along a single bilateral transfer line. -/
theorem arbitrary_polynomial_fixed_market {n : ℕ} (P : MvPolynomial (Option (Fin n)) ℚ) :
    ∃ m : BilateralMarket, m.Implements P := by
  classical
  obtain ⟨M, _, hHbox, hHb, hH0, hHreal, hHrat⟩ := Encoding.exists_realEquation P
  let J := Encoding.Coord (Fin n)
  let H := Encoding.realEquation P M
  let RN : ℕ := 8 * (Fintype.card J + 1)
  let R := (RN : ℚ)
  have hR : 0 < R := by
    dsimp [R, RN]
    positivity
  have hRnat : (R : ℝ) = 8 * ((Fintype.card J : ℝ) + 1) := by
    simp [R, RN]
  have hRchart : 7 * (Fintype.card J : ℝ) < (R : ℝ) := by
    rw [hRnat]
    linarith [show (0 : ℝ) ≤ Fintype.card J by positivity]
  have hR8 : (7 : ℝ) ≤ R := by
    rw [hRnat]
    linarith [show (0 : ℝ) ≤ Fintype.card J by positivity]
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast hR
  let f := Encoding.field P M
  let compiled (i : J) :=
    (Compiled.exists_compiled (B := (R : ℝ) + 2) (by linarith) (f i)).some
  let A := Compiled.FamilyRegisters compiled
  let _ : Fintype A := Compiled.familyFintype compiled
  let c : Program J A := Program.ofCompiled compiled
  let pivot : J := .b
  have hvalid : c.code.Valid ((R : ℝ) + 2) := Compiled.family_valid compiled
  have hHnonneg (t : ℝ) (x : J → ℝ) : 0 ≤ H t x :=
    BoundedEquation.equation_nonneg _ _ _ _ _
  obtain ⟨cap, hcap, hchart⟩ := c.chart hRchart hR8 hvalid hHnonneg hHbox
    (fun t x hx i ↦ (Compiled.family_correct compiled hx i).trans (Encoding.eval_field P M t x i))
  obtain ⟨ε, hε₀, hε₁⟩ := exists_rat_btwn (show (0 : ℝ) < cap / 2 by linarith)
  have hε : (0 : ℚ) < ε := by exact_mod_cast hε₀
  have h2ε : 2 * (ε : ℝ) ≤ cap := by linarith
  have hεcap : (ε : ℝ) ≤ cap := by linarith
  obtain ⟨K, hK⟩ := c.exists_topup pivot hR hε
  let m := c.market pivot R ε K
  let W : Index J A → ℝ := weights (ε : ℝ)
  let a := c.rawRecipeReal R (weights ε)
  let w := c.rawEndowment pivot R (weights ε) K
  let coord (t : ℝ) (p : Good J A → ℝ) := stateOf t (R : ℝ) (ε : ℝ) p
  let canonical (t : ℝ) (z : J → ℝ) : State J (Aux A) := (t, z, c.run t z)
  let canonicalPrice (t : ℝ) (z : J → ℝ) :=
    inversePrices (R : ℝ) W (join z (c.run t z))
  let publish (p : Good J A → ℝ) := normalizePrice (fun j ↦ (scaleReal R ε j)⁻¹) p
  let bundle (x : Trader c → Good J A → ℝ) :=
    fun i ↦ changeUnits (scaleReal R ε) (x i)
  have hW (j : Index J A) : 0 < W j := by
    have hw := weights_positive (P := J) (A := A) hε j
    change 0 < weights (ε : ℝ) j
    rw [← weights_cast]
    exact Rat.cast_pos.mpr hw
  have hraw_w (t : ℝ) (ht : t ∈ Icc 0 1) (i : Trader c) (j : Good J A) :
      0 ≤ w t i j := (hK t ht i j).le
  have hraw_a := c.recipe_positive hR (weights_positive hε)
  have hbranch (t : ℝ) (ht : t ∈ Icc 0 1) {p : Good J A → ℝ}
      {x : Trader c → Good J A → ℝ} (he : IsEquilibrium a (w t) p x) :
      (H t (coord t p).2.1 = 0 ∨ (coord t p).2.1 = fun _ ↦ 5) ∧
        (coord t p).2.2 = c.run t (coord t p).2.1 := by
    obtain ⟨μ, hμ⟩ := (c.exists_raw_equilibrium_iff pivot hR hε K ht (hraw_w t ht)
      he.price_nonnegative he.price_sum).mp ⟨x, he⟩
    obtain ⟨_, hb, hr, _⟩ := (hchart ε hε₀ hεcap (coord t p) μ).mp hμ
    exact ⟨hb, hr⟩
  have hint (t : ℝ) (ht : t ∈ Icc 0 1) (z : J → ℝ)
      (hz : H t z = 0 ∨ z = fun _ ↦ 5) :
      (∀ j, 1 < join z (c.run t z) j) ∧
      (∑ j, W j * (join z (c.run t z) j - 1)) < (R : ℝ) := by
    have hbox (i : J) : z i ∈ Icc (2 : ℝ) 8 := by
      rcases hz with h | h
      · exact hHbox t ht z h i
      · rw [h]
        norm_num
    have hb : InBox ((R : ℝ) + 2) (inputs t z) := ideal_box hRpos.le ht
      (fun i ↦ by linarith [(hbox i).1]) (fun i ↦ by linarith [(hbox i).2])
    have ha' (j : Aux A) := c.run_interior hvalid ht hb j
    refine ⟨fun j ↦ ?_, ?_⟩
    · cases j with
      | inl i => exact (by norm_num : (1 : ℝ) < 2).trans_le (hbox i).1
      | inr j => exact ha' j
    · have hcap' := ((hchart (2 * ε) (by positivity) h2ε (canonical t z) 0).mpr
        ⟨ht, hz, rfl, rfl⟩).capacity_le
      have hm : 0 < auxiliaryUse (canonical t z) :=
        Finset.sum_pos' (fun j _ ↦ sub_nonneg.mpr (ha' j).le)
          ⟨g, Finset.mem_univ _, sub_pos.mpr (ha' g)⟩
      have hh := mul_pos hε₀ hm
      change (∑ j, weights (ε : ℝ) j * (join z (c.run t z) j - 1)) < _
      rw [show (∑ j, weights (ε : ℝ) j * (join z (c.run t z) j - 1)) =
        primaryUse (canonical t z) + ε * auxiliaryUse (canonical t z) from
          weighted_use (ε : ℝ) (canonical t z)]
      linarith
  have hcanonical (t : ℝ) (ht : t ∈ Icc 0 1) (z : J → ℝ)
      (hz : H t z = 0 ∨ z = fun _ ↦ 5) :
      (∀ j, 0 < canonicalPrice t z j) ∧ coord t (canonicalPrice t z) = canonical t z ∧
        ∃ x, IsEquilibrium a (w t) (canonicalPrice t z) x := by
    obtain ⟨hi, hu⟩ := hint t ht z hz
    have hpos := inversePrices_positive hRpos hW hi hu
    have hcoord : coord t (canonicalPrice t z) = canonical t z :=
      stateOf_inverse hRpos hε₀ (canonical t z)
    refine ⟨hpos, hcoord, ?_⟩
    apply (c.exists_raw_equilibrium_iff pivot hR hε K ht (hraw_w t ht)
      (fun j ↦ (hpos j).le) (inversePrices_sum _ _ _)).mpr
    change ∃ μ, FeasibleChart (R : ℝ) c.primary c.auxiliary (ε : ℝ)
      (coord t (canonicalPrice t z)) μ
    rw [hcoord]
    exact ⟨0, (hchart ε hε₀ hεcap (canonical t z) 0).mpr ⟨ht, hz, rfl, rfl⟩⟩
  have hany_price (t : ℝ) (ht : t ∈ Icc 0 1) {p : Good J A → ℝ}
      {x : Trader c → Good J A → ℝ} (he : IsEquilibrium a (w t) p x) :
      p = canonicalPrice t (coord t p).2.1 ∧ ∀ j, 0 < p j := by
    obtain ⟨hb, ha⟩ := hbranch t ht he
    have hh : join (coord t p).2.1 (c.run t (coord t p).2.1) = coordinates R W p := by
      rw [← ha]; exact stateOf_join t R ε p
    have hp : p = canonicalPrice t (coord t p).2.1 := by
      unfold canonicalPrice
      rw [hh, inversePrices_coordinates hRpos.ne' (fun j ↦ (hW j).ne') he.price_sum]
    exact ⟨hp, fun j ↦ hp.symm ▸ (hcanonical t ht _ hb).1 j⟩
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  let fives : J → ℝ := fun _ ↦ 5
  let p₀ := canonicalPrice 0 fives
  obtain ⟨hp₀, hcoord₀, x₀, he₀⟩ :=
    hcanonical 0 hzero fives (Or.inr rfl)
  have hscaled (t : ℝ) {p : Good J A → ℝ} {x : Trader c → Good J A → ℝ}
      (he : IsEquilibrium a (w t) p x) : m.equilibrium t (publish p) (bundle x) :=
    (c.market_eq_iff pivot K hR hε).mpr ⟨p, x, he, rfl, rfl⟩
  have hchanges (t : ℝ) (ht : t ∈ Icc 0 1)
      {p : Good J A → ℝ} {x : Trader c → Good J A → ℝ} (he : IsEquilibrium a (w t) p x) :
      m.changes (bundle x₀) (bundle x) =
        (2 * ((coord t p).2.1 pivot - 5) - t, (t - 2 * ((coord t p).2.1 pivot - 5)) / 4) := by
    obtain ⟨_, hs⟩ := hbranch t ht he
    have hg : (coord t p).2.2 g = 2 := by rw [hs]; rfl
    have hh : (coord t p).2.2 h = 3 := by rw [hs]; rfl
    have hg₀ : (coord 0 p₀).2.2 g = 2 := by rw [hcoord₀]; rfl
    have hh₀ : (coord 0 p₀).2.2 h = 3 := by rw [hcoord₀]; rfl
    change (m.utility (donor c) (changeUnits _ (x (donor c))) -
        m.utility (donor c) (changeUnits _ (x₀ (donor c))),
      m.utility (recipient c) (changeUnits _ (x (recipient c))) -
        m.utility (recipient c) (changeUnits _ (x₀ (recipient c)))) = _
    dsimp [m]
    rw [c.market_utility pivot K hR hε, c.market_utility pivot K hR hε,
      c.market_utility pivot K hR hε, c.market_utility pivot K hR hε,
      c.donor_utility pivot K hR hε (hraw_w t ht) he hg,
      c.recipient_utility pivot K hR hε (hraw_w t ht) he hg hh,
      c.donor_utility pivot K hR hε (hraw_w 0 hzero) he₀ hg₀,
      c.recipient_utility pivot K hR hε (hraw_w 0 hzero) he₀ hg₀ hh₀]
    change (_ - ((K : ℝ) + (2 * ((coord 0 p₀).2.1 pivot - 5) - 0)),
      _ - ((K : ℝ) + (0 - 2 * ((coord 0 p₀).2.1 pivot - 5)) / 4)) = _
    rw [hcoord₀]
    change (_ - ((K : ℝ) + (2 * (5 - 5) - 0)),
      _ - ((K : ℝ) + (0 - 2 * (5 - 5)) / 4)) = _
    congr 1 <;> ring
  have hup (t : ℝ) {x : Trader c → Good J A → ℝ} (ht : 0 < t)
      (hc : m.changes (bundle x₀) (bundle x) = (t, -t / 4)) :
      m.reverses (bundle x₀) (bundle x) := by
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    unfold BilateralMarket.changes at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hdown (t : ℝ) {x : Trader c → Good J A → ℝ} (ht : 0 < t)
      (hc : m.changes (bundle x₀) (bundle x) = (-t, t / 4)) :
      ¬m.reverses (bundle x₀) (bundle x) := by
    intro he
    have h1 := congrArg Prod.fst hc
    unfold BilateralMarket.changes at h1
    linarith [he.1]
  refine ⟨m, c.market_recipe_pos pivot K hR hε, ?_, publish p₀, bundle x₀,
    hscaled 0 he₀, ?_, ?_, ?_⟩
  · intro t ht₀ ht₁ i j
    change 0 < (c.market pivot R ε K).endowment t i j
    rw [c.market_endowment pivot K hR hε]
    exact mul_pos (scaleReal_pos hR hε j) (hK t ⟨ht₀, ht₁⟩ i j)
  · intro q y he
    obtain ⟨p, x, hu, rfl, rfl⟩ := (c.market_eq_iff pivot K hR hε).mp he
    have hz : (coord 0 p).2.1 = fives := ((hbranch 0 hzero hu).1).elim (hH0 _) id
    obtain ⟨hp, hpos⟩ := hany_price 0 hzero hu
    rw [hz] at hp
    change p = p₀ at hp
    subst p
    have hx : x = x₀ := (equilibrium_eq_minimumDemand hraw_a (hraw_w 0 hzero) hpos hu).trans
      (equilibrium_eq_minimumDemand hraw_a (hraw_w 0 hzero) hpos he₀).symm
    exact ⟨rfl, congrArg bundle hx⟩
  · intro t htp ht₁
    let ht : t ∈ Icc (0 : ℝ) 1 := ⟨htp.le, ht₁⟩
    refine ⟨?_, ?_, ?_⟩
    · intro q y hy
      obtain ⟨p, x, he, rfl, rfl⟩ := (c.market_eq_iff pivot K hR hε).mp hy
      have hh := hchanges t ht he
      rcases (hbranch t ht he).1 with hp | hp
      · left
        rw [hh, hHb t _ hp]
        congr 1 <;> ring
      · right
        rw [hh, hp]
        congr 1 <;> ring
    · obtain ⟨z, hz⟩ := hHreal t
      obtain ⟨_, hcoord, x, hx⟩ := hcanonical t ht z (Or.inl hz)
      refine ⟨_, _, hscaled t hx, ?_⟩
      rw [hchanges t ht hx, hcoord]
      change (2 * (z pivot - 5) - t, (t - 2 * (z pivot - 5)) / 4) = _
      rw [hHb t z hz]
      congr 1 <;> ring
    · obtain ⟨_, hcoord, x, hx⟩ := hcanonical t ht fives (Or.inr rfl)
      refine ⟨_, _, hscaled t hx, ?_⟩
      rw [hchanges t ht hx, hcoord]
      change (2 * (5 - 5) - t, (t - 2 * (5 - 5)) / 4) = _
      congr 1 <;> ring
  · intro t ht₀ ht₁
    have htp : 0 < (t : ℝ) := by exact_mod_cast ht₀
    let ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨htp.le, by exact_mod_cast ht₁⟩
    constructor
    · rintro ⟨q,y,hEq,hrev,hsettle⟩
      obtain ⟨p,x,he,rfl,rfl⟩ := (c.market_eq_iff pivot K hR hε).mp hEq
      have hs := (c.market_settles_iff pivot K hR hε t x).mp hsettle
      have hpos := (hany_price t ht he).2
      obtain ⟨z, hz⟩ := c.settlement_recovers pivot K hR hε (hraw_w t ht) he (hpos none) hs
      apply (hHrat t ht₀).mp
      refine ⟨z, ?_⟩
      rw [hz]
      rcases (hbranch t ht he).1 with hb | hb
      · exact hb
      · exfalso
        apply hdown t htp _ hrev
        rw [hchanges t ht he, hb]
        congr 1 <;> ring
    · intro hr
      obtain ⟨z, hz⟩ := (hHrat t ht₀).mpr hr
      let xR : J → ℝ := fun i ↦ (z i : ℝ)
      obtain ⟨hp, hcoord, x, he⟩ := hcanonical t ht xR (Or.inl hz)
      have hx : m.changes (bundle x₀) (bundle x) = ((t : ℝ), -(t : ℝ) / 4) := by
        rw [hchanges t ht he, hcoord]
        change (2 * (xR pivot - 5) - (t : ℝ), ((t : ℝ) - 2 * (xR pivot - 5)) / 4) = _
        rw [hHb t xR hz]
        congr 1 <;> ring
      refine ⟨_, _, hscaled t he, hup t htp hx, (c.market_settles_iff pivot K hR hε t x).mpr ?_⟩
      have hdy (j : Aux A) := c.run_rat t z j
      choose ar har using hdy
      let pQ := inversePrices R (weights ε) (join z ar)
      have hpQ : (fun j ↦ (pQ j : ℝ)) = canonicalPrice t xR := by
        funext j
        unfold pQ canonicalPrice
        rw [inversePrices_cast, weights_cast]
        congr 2
        funext i
        cases i with
        | inl i => rfl
        | inr i => exact har i
      exact c.settlement_of_rational_price pivot K hR hε (hraw_w t ht)
        (fun j ↦ (congrFun hpQ j).symm ▸ hp j) (hpQ.symm ▸ he)

end ExactSettlement
