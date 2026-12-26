/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Policy
public import ExactSettlement.PriceChart
import Mathlib.Tactic

/-!
# From instruction rows to actual households

A fraction yields one household. A constant-recipe household cancels all fixed linear
terms in the aggregate signed endowments. The gift is carried by a pair of opposite
directions. Additional constant-recipe households expose each primary coordinate in
consumption without adding a fraction to any row.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Classical
open ExactSettlement.Instructions ExactSettlement.Simplex ExactSettlement.Boundary

namespace ExactSettlement.Policy

variable {P A : Type}

abbrev Index (P A : Type) := P ⊕ Aux A
abbrev Good (P A : Type) := Option (Index P A)

abbrev FractionTrader (c : Program P A) :=
  Σ i : Index P A, Fin (c.rows i).terms.length

abbrev RawTrader (c : Program P A) := FractionTrader c ⊕ (Fin 3 ⊕ P)
abbrev Trader (c : Program P A) := Option (RawTrader c)

abbrev rawDonor (c : Program P A) : RawTrader c := .inr (.inl 0)
abbrev rawRecipient (c : Program P A) : RawTrader c := .inr (.inl 1)

abbrev donor (c : Program P A) : Trader c := some (rawDonor c)
abbrev recipient (c : Program P A) : Trader c := some (rawRecipient c)
abbrev probe (c : Program P A) (i : P) : Trader c := some (.inr (.inr i))

abbrev giftGood (P A : Type) : Good P A := some (.inr g)

def recipeAt (i : Index P A) (plusOne : Bool) : Affine (Index P A) :=
  .add (.constant (if plusOne then 1 else 0)) (.coordinate i)

def recipientRecipe : Affine (Index P A) := recipeAt (.inr h) true

def bRead (b : P) : Affine (Index P A) := .add (.coordinate (.inl b)) (.constant (-5))

def Program.rawRecipe (c : Program P A) : RawTrader c → Affine (Index P A)
  | .inl ⟨i,j⟩ => recipeAt i ((c.rows i).terms.get j).plusOne
  | .inr (.inl i) => if i = 0 then .constant 1 else recipientRecipe
  | .inr (.inr _) => .constant 1

def Program.rawInitial (c : Program P A) (b : P) : RawTrader c → Affine (Index P A)
  | .inl ⟨i,j⟩ => ((c.rows i).terms.get j).numerator
  | .inr (.inl i) => if i = 1 then .scale (-2) (bRead b) else .scale 2 (bRead b)
  | .inr (.inr i) => .coordinate (.inl i)

def giftAxis : Affine (Index P A) := .add (.coordinate (.inr g)) (.constant (-1))

def Program.slope (c : Program P A) : Trader c → Good P A → ℚ :=
  fun i j ↦ if i = donor c then -giftAxis.coefficients j
    else if i = recipient c then giftAxis.coefficients j else 0

def Program.recipeCoeffs (c : Program P A) : Trader c → Good P A → ℚ :=
  fun i ↦ (i.elim (.constant 1) c.rawRecipe).coefficients

variable [Fintype P] [Fintype A]

/-- The initial signed forms include the correction household at index `none`. -/
def Program.initialCoeffs (c : Program P A) (b : P) : Trader c → Good P A → ℚ
  | some i => (c.rawInitial b i).coefficients
  | none => fun j ↦ j.elim 0 (fun k ↦ -∑ i, (c.rawInitial b i).coefficients (some k) -
      (c.rows k).offset)

def Program.signed (c : Program P A) (b : P) (t : ℝ) (i : Trader c) : Form (Index P A) :=
  fun j ↦ (c.initialCoeffs b i j : ℝ) + t * (c.slope i j : ℝ)

def Program.realRecipeCoeffs (c : Program P A) (i : Trader c) : Form (Index P A) :=
  fun j ↦ (c.recipeCoeffs i j : ℝ)

def Program.rawRecipePhysical (c : Program P A) (R : ℚ) (w : Index P A → ℚ) (i : Trader c) :
    Good P A → ℚ := physicalRat R w (c.recipeCoeffs i)

def Program.rawInitialPhysical (c : Program P A) (b : P) (R : ℚ)
    (w : Index P A → ℚ) (K : ℕ) (i : Trader c) (j : Good P A) : ℚ :=
  physicalRat R w (c.initialCoeffs b i) j + K * c.rawRecipePhysical R w i j

def Program.rawEndowment (c : Program P A) (b : P) (R : ℚ)
    (w : Index P A → ℚ) (K : ℕ) (t : ℝ) (i : Trader c) : Good P A → ℝ :=
  toppedEndowment (physical (R : ℝ) (fun j ↦ w j) (c.realRecipeCoeffs i))
    (physical (R : ℝ) (fun j ↦ w j) (c.signed b t i)) K

def Program.rawRecipeReal (c : Program P A) (R : ℚ)
    (w : Index P A → ℚ) (i : Trader c) : Good P A → ℝ :=
  physical (R : ℝ) (fun j ↦ w j) (c.realRecipeCoeffs i)

theorem Program.recipe_cast (c : Program P A) (R : ℚ) (w : Index P A → ℚ)
    (i : Trader c) (j : Good P A) :
    (c.rawRecipePhysical R w i j : ℝ) = c.rawRecipeReal R w i j :=
  physicalRat_cast _ _ _ _

omit [Fintype P] [Fintype A] in
theorem eval_recipeAt (i : Index P A) (o : Bool) (x : Index P A → ℝ) :
    (recipeAt i o).real x = x i + if o then 1 else 0 := by
  cases o <;> simp [recipeAt, Affine.real, Affine.eval, add_comm]

omit [Fintype P] [Fintype A] in
theorem coefficient_recipeAt (i j : Index P A) (o : Bool) :
    (recipeAt i o).coefficients (some j) = if j = i then 1 else 0 := by
  simp [recipeAt, Affine.coefficients]

omit [Fintype P] [Fintype A] in
theorem eval_giftAxis (x : Index P A → ℝ) :
    (giftAxis : Affine (Index P A)).real x = x (.inr g) - 1 := by
  simp [giftAxis, Affine.real, Affine.eval, sub_eq_add_neg]

omit [Fintype P] [Fintype A] in
theorem giftAxis_coefficients :
    (fun j ↦ ((giftAxis : Affine (Index P A)).coefficients j : ℝ)) =
      coordinateTransfer (.inr g) := by
  funext j
  cases j <;> simp [giftAxis, Affine.coefficients, coordinateTransfer, apply_ite]

private theorem physical_constant (R : ℝ) (w : Index P A → ℝ) (j : Good P A) :
    physical R w (fun k ↦ ((Affine.constant 1 : Affine (Index P A)).coefficients k : ℝ)) j = 1 := by
  cases j <;> simp [physical, eval, Affine.coefficients]

private theorem physical_recipeAt {R : ℝ} (hR : 0 < R) {w : Index P A → ℝ}
    (hw : ∀ j, 0 < w j) (i : Index P A) (o : Bool) (j : Good P A) :
    0 < physical R w (fun k ↦ ((recipeAt i o).coefficients k : ℝ)) j := by
  cases j with
  | none =>
    simp only [physical, Affine.simplex_eval_coefficients, eval_recipeAt,
      Option.elim_none, add_zero]
    cases o <;> norm_num
  | some j =>
    simp only [physical, Affine.simplex_eval_coefficients, eval_recipeAt, Option.elim_some,
      coefficient_recipeAt, apply_ite, Rat.cast_one, Rat.cast_zero]
    have hdiv := (div_pos hR (hw j)).le
    split <;> cases o <;> simp <;> linarith

theorem Program.recipe_positive (c : Program P A) {R : ℚ} (hR : 0 < R)
    {w : Index P A → ℚ} (hw : ∀ j, 0 < w j) (i : Trader c) (j : Good P A) :
    0 < c.rawRecipeReal R w i j := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hwr (j : Index P A) : 0 < (w j : ℝ) := by exact_mod_cast hw j
  have hconst : 0 < physical (R : ℝ) (fun j ↦ w j)
      (fun k ↦ ((Affine.constant 1 : Affine (Index P A)).coefficients k : ℝ)) j := by
    rw [physical_constant]
    norm_num
  cases i with
  | none => exact hconst
  | some i =>
    rcases i with ⟨i,j'⟩ | (i | i)
    · exact physical_recipeAt hr hwr i _ j
    · by_cases he : i = 0
      · subst i
        exact hconst
      · have hform : c.realRecipeCoeffs (some (.inr (.inl i))) =
            fun k ↦ ((recipientRecipe : Affine (Index P A)).coefficients k : ℝ) := by
          funext k
          change ((if i = 0 then Affine.constant 1 else recipientRecipe).coefficients k : ℝ) = _
          rw [ite_eq_right he]
        change 0 < physical _ _ (c.realRecipeCoeffs _) j
        rw [hform]
        exact physical_recipeAt hr hwr (.inr h) true j
    · exact hconst

/-- The opposite directions of the gift cancel in every affine coefficient. -/
theorem Program.slope_sum (c : Program P A) (j : Good P A) :
    ∑ i : RawTrader c, c.slope (some i) j = 0 := by
  classical
  have hne : rawDonor c ≠ rawRecipient c := by simp
  have h (i : RawTrader c) : c.slope (some i) j =
      (if i = rawDonor c then -giftAxis.coefficients j else 0) +
      (if i = rawRecipient c then giftAxis.coefficients j else 0) := by
    by_cases hd : i = rawDonor c
    · subst i; simp [Program.slope, hne]
    · by_cases hr : i = rawRecipient c <;> simp [Program.slope, hd, hr]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_add_cancel]

theorem Program.total_original_signed (c : Program P A) (b : P) (t : ℝ) (j : Index P A) :
    (∑ i : RawTrader c, c.signed b t (some i) (some j)) =
      ∑ i : RawTrader c, ((c.rawInitial b i).coefficients (some j) : ℝ) := by
  simp only [Program.signed, Program.initialCoeffs, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [← Rat.cast_sum, c.slope_sum, Rat.cast_zero, mul_zero, add_zero]

private theorem list_sum_get {T : Type*} {R : Type*} [AddCommMonoid R] (l : List T) (f : T → R) :
    (∑ j : Fin l.length, f (l.get j)) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map l f

/-- All nonconstant coordinates of the signed excess agree with their instruction rows. -/
theorem Program.excess_agrees (c : Program P A) (b : P) (s : State P (Aux A))
    (hx : ∀ j, 1 ≤ join s.2.1 s.2.2 j) (j : Index P A) :
    excessForm c.realRecipeCoeffs (c.signed b s.1) (join s.2.1 s.2.2) (some j) =
      (c.rows j).excess (join s.2.1 s.2.2) (join s.2.1 s.2.2 j) +
      if j = .inr h then s.1 * (s.2.2 g - 1) / Row.denominator true (s.2.2 h) else 0 := by
  let x := join s.2.1 s.2.2
  let f (i : RawTrader c) : Form (Index P A) := c.realRecipeCoeffs (some i)
  let e (i : RawTrader c) : Form (Index P A) := c.signed b s.1 (some i)
  let totals (j : Index P A) := ∑ i : RawTrader c, ((c.rawInitial b i).coefficients (some j) : ℝ)
  let offset (j : Index P A) := ((c.rows j).offset : ℝ)
  have hA : c.realRecipeCoeffs = fun i : Trader c ↦ i.elim constantRecipe f := by
    funext i j
    cases i with
    | none => cases j <;> simp [Program.realRecipeCoeffs, Program.recipeCoeffs,
        Affine.coefficients, constantRecipe]
    | some i => rfl
  have hE : c.signed b s.1 =
      fun i : Trader c ↦ i.elim (fun k ↦ k.elim 0 (fun l ↦ -totals l - offset l)) e := by
    funext i j
    cases i with
    | none =>
      cases j <;>
        simp [Program.signed, Program.initialCoeffs, Program.slope, totals, offset, Rat.cast_sum]
    | some i => rfl
  change excessForm c.realRecipeCoeffs (c.signed b s.1) x (some j) = _
  rw [hA, hE, excessForm_add_constant_recipe f e totals offset x
    (c.total_original_signed b s.1)]
  let factor (i : RawTrader c) := eval (e i) x / eval (f i) x * f i (some j)
  change (∑ i, factor i) + offset j = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hfrac (p : FractionTrader c) :
      factor (.inl p) =
        if p.1 = j then
          ((c.rows p.1).terms.get p.2).numerator.real x /
            Row.denominator ((c.rows p.1).terms.get p.2).plusOne (x p.1) else 0 := by
    obtain ⟨i,l⟩ := p
    have hrecipe := eval_recipeAt i ((c.rows i).terms.get l).plusOne x
    by_cases hij : i = j
    · subst i
      simp only [factor, e, f, Program.realRecipeCoeffs, Program.recipeCoeffs, Program.rawRecipe,
        Option.elim_some, coefficient_recipeAt, ite_true, Rat.cast_one, mul_one]
      have hd : eval (c.realRecipeCoeffs (some (.inl ⟨j,l⟩))) x =
          Row.denominator ((c.rows j).terms.get l).plusOne (x j) := by
        change eval
          (fun k ↦ ((recipeAt j ((c.rows j).terms.get l).plusOne).coefficients k : ℝ)) x = _
        rw [Affine.simplex_eval_coefficients, hrecipe, Row.denominator, max_eq_right (hx j)]
      rw [hd]
      have hzero : c.slope (some (Sum.inl ⟨j,l⟩)) = 0 := by
        funext k
        simp [Program.slope]
      have he' : c.signed b s.1 (some (Sum.inl ⟨j,l⟩)) =
          fun k ↦ (((c.rows j).terms.get l).numerator.coefficients k : ℝ) := by
        funext k
        simp [Program.signed, Program.initialCoeffs, hzero, Program.rawInitial]
      rw [he', Affine.simplex_eval_coefficients]
    · simp [factor, f, Program.realRecipeCoeffs, Program.recipeCoeffs, Program.rawRecipe,
        coefficient_recipeAt, hij, Ne.symm hij]
  have hsumfrac : (∑ p : FractionTrader c, factor (.inl p)) =
      ((c.rows j).terms.map fun t ↦ t.numerator.real x / Row.denominator t.plusOne (x j)).sum := by
    simp_rw [hfrac]
    rw [Fintype.sum_sigma]
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    exact list_sum_get (c.rows j).terms
      (fun t ↦ t.numerator.real x / Row.denominator t.plusOne (x j))
  have hprobe (i : P) : factor (.inr (.inr i)) = 0 := by
    simp [factor, f, Program.realRecipeCoeffs, Program.recipeCoeffs, Program.rawRecipe,
      Affine.coefficients]
  have hspecial : (∑ i : Fin 3, factor (.inr (.inl i))) =
      if j = .inr h then s.1 * (s.2.2 g - 1) / Row.denominator true (s.2.2 h) else 0 := by
    have h0 : factor (.inr (.inl 0)) = 0 := by
      simp [factor, f, Program.realRecipeCoeffs, Program.recipeCoeffs, Program.rawRecipe,
        Affine.coefficients]
    have h1 : factor (.inr (.inl 1)) =
        if j = .inr h then (-2 * (s.2.1 b - 5) + s.1 * (s.2.2 g - 1)) /
          (s.2.2 h + 1) else 0 := by
      have hf : f (.inr (.inl 1)) =
          fun k ↦ ((recipientRecipe : Affine (Index P A)).coefficients k : ℝ) := rfl
      have he' : e (.inr (.inl 1)) = fun k ↦
          (((bRead b).scale (-2)).coefficients k : ℝ) + s.1 * (giftAxis.coefficients k : ℝ) := by
        funext k
        norm_num [e, Program.signed, Program.initialCoeffs, Program.rawInitial, Program.slope]
      rw [show factor (.inr (.inl 1)) =
        eval (e (.inr (.inl 1))) x / eval (f (.inr (.inl 1))) x * f (.inr (.inl 1)) (some j) by rfl,
        hf, Affine.simplex_eval_coefficients, recipientRecipe, eval_recipeAt]
      have hden : x (.inr h) + (if true then (1 : ℝ) else 0) = s.2.2 h + 1 := rfl
      rw [hden]
      dsimp only
      rw [coefficient_recipeAt]
      have hlinear : eval (e (.inr (.inl 1))) x =
          -2 * (s.2.1 b - 5) + s.1 * (s.2.2 g - 1) := by
        rw [he']
        simp only [eval, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hf₁ : eval (fun k ↦ (((bRead b).scale (-2)).coefficients k : ℝ)) x =
            -2 * (s.2.1 b - 5) := by
          rw [Affine.simplex_eval_coefficients]
          simp [Affine.real, Affine.eval, bRead, x, sub_eq_add_neg]
        have hf₂ := eval_giftAxis x
        rw [← Affine.simplex_eval_coefficients] at hf₂
        unfold eval at hf₁ hf₂
        rw [show x (.inr g) = s.2.2 g by rfl] at hf₂
        linarith only [hf₁, congrArg (s.1 * ·) hf₂]
      rw [hlinear]
      by_cases hj : j = .inr h <;> simp [hj]
    have h2 : factor (.inr (.inl 2)) =
        if j = .inr h then (2 * (s.2.1 b - 5)) / (s.2.2 h + 1) else 0 := by
      have hf : f (.inr (.inl 2)) =
          fun k ↦ ((recipientRecipe : Affine (Index P A)).coefficients k : ℝ) :=
        by rfl
      have he' : e (.inr (.inl 2)) =
          fun k ↦ (((bRead b).scale 2).coefficients k : ℝ) := by
        funext k
        norm_num [e, Program.signed, Program.initialCoeffs, Program.rawInitial, Program.slope]
      rw [show factor (.inr (.inl 2)) =
        eval (e (.inr (.inl 2))) x / eval (f (.inr (.inl 2))) x * f (.inr (.inl 2)) (some j) by rfl,
        hf, Affine.simplex_eval_coefficients, recipientRecipe, eval_recipeAt, he',
        Affine.simplex_eval_coefficients]
      dsimp only
      rw [coefficient_recipeAt]
      by_cases hj : j = .inr h <;> simp [hj, Affine.real, Affine.eval, bRead, x, sub_eq_add_neg]
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero]
    change factor (.inr (.inl 0)) + (factor (.inr (.inl 1)) + factor (.inr (.inl 2))) = _
    rw [h0, h1, h2, zero_add]
    by_cases hj : j = .inr h
    · have hh : 1 ≤ s.2.2 h := hx (.inr h)
      simp only [hj, ite_true, Row.denominator, max_eq_right hh]
      rw [← add_div]
      ring
    · simp [hj]
  rw [hsumfrac, hspecial]
  simp [hprobe, Row.excess, x]
  ring

end ExactSettlement.Policy
