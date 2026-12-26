/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Realization
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-!
# Affine price coordinates for the exchange realization

The physical goods are indexed by the vertices of a weighted simplex. Their prices are the
barycentric coordinates. An affine form in the corresponding price chart is implemented
as the bundle of its values at the vertices.
-/

@[expose] public section

open scoped BigOperators

namespace ExactSettlement.Simplex

variable {J I : Type*} [Fintype J]

/-- An affine form with constant coefficient at `none` and linear coefficients at `some j`. -/
abbrev Form (J : Type*) := Option J → ℝ

/-- Evaluation of an affine form. -/
def eval (f : Form J) (x : J → ℝ) : ℝ :=
  f none + ∑ j, f (some j) * x j

/-- The affine coordinates of barycentric prices. -/
noncomputable def coordinates (R : ℝ) (w : J → ℝ) (p : Option J → ℝ) (j : J) : ℝ :=
  1 + R / w j * p (some j)

/-- A physical bundle obtained by evaluating an affine form at the simplex vertices. -/
noncomputable def physical (R : ℝ) (w : J → ℝ) (f : Form J) : Option J → ℝ :=
  fun k ↦ eval f (fun _ ↦ 1) + k.elim 0 (fun j ↦ R / w j * f (some j))

/-- The value of a physical bundle agrees with evaluation in the affine price chart. -/
theorem value_physical (R : ℝ) (w : J → ℝ) (f : Form J) {p : Option J → ℝ}
    (hp : ∑ j, p j = 1) : value p (physical R w f) = eval f (coordinates R w p) := by
  let base := eval f (fun _ ↦ 1)
  change (∑ k, p k * (base + k.elim 0 (fun j ↦ R / w j * f (some j)))) =
    f none + ∑ j, f (some j) * (1 + R / w j * p (some j))
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hp, one_mul, Fintype.sum_option]
  have he :
      (∑ j, p (some j) * (Option.elim (some j) 0 (fun j ↦ R / w j * f (some j)))) =
        ∑ j, f (some j) * (R / w j * p (some j)) := by
    apply Finset.sum_congr rfl
    intro j _
    change p (some j) * (R / w j * f (some j)) = _
    ring
  simp only [Option.elim_none, mul_zero, zero_add, he]
  unfold base eval
  simp [mul_one, add_assoc]

private theorem eval_sub (x : J → ℝ) (f g : Form J) :
    eval (f - g) x = eval f x - eval g x := by
  simp only [eval, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem eval_mul (x : J → ℝ) (r : ℝ) (f : Form J) :
    eval (fun k ↦ r * f k) x = r * eval f x := by
  simp only [eval, mul_add, Finset.mul_sum, mul_assoc]

private theorem eval_sum [Fintype I] (x : J → ℝ) (f : I → Form J) :
    eval (fun k ↦ ∑ i, f i k) x = ∑ i, eval (f i) x := by
  simp only [eval, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ f i (some j) * x j)]

private theorem physical_sub (R : ℝ) (w : J → ℝ) (f g : Form J) (k : Option J) :
    physical R w (f - g) k = physical R w f k - physical R w g k := by
  cases k
  · simp [physical, eval_sub]
  · simp [physical, eval_sub, mul_sub]; ring

private theorem physical_mul (R : ℝ) (w : J → ℝ) (r : ℝ) (f : Form J) (k : Option J) :
    physical R w (fun l ↦ r * f l) k = r * physical R w f k := by
  cases k
  · simp [physical, eval_mul]
  · simp [physical, eval_mul]; ring

private theorem physical_sum [Fintype I] (R : ℝ) (w : J → ℝ) (f : I → Form J) (k : Option J) :
    physical R w (fun l ↦ ∑ i, f i l) k = ∑ i, physical R w (f i) k := by
  cases k <;> simp [physical, eval_sum, Finset.mul_sum, Finset.sum_add_distrib]

/-- The coefficients of total minimum excess demand at a chart point. -/
noncomputable def excessForm [Fintype I] (a e : I → Form J) (x : J → ℝ) : Form J :=
  fun k ↦ ∑ i, (eval (e i) x / eval (a i) x * a i k - e i k)

/-- Walras' law for the signed excess form. -/
theorem eval_excessForm [Fintype I] (a e : I → Form J) (x : J → ℝ)
    (ha : ∀ i, eval (a i) x ≠ 0) : eval (excessForm a e x) x = 0 := by
  unfold excessForm
  rw [eval_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change eval ((fun k ↦ eval (e i) x / eval (a i) x * a i k) - e i) x = 0
  rw [eval_sub, eval_mul, div_mul_cancel₀ _ (ha i), sub_self]

/-- At given normalized prices, the signed economy has an equilibrium allocation exactly when
excess demand evaluated at each vertex is nonpositive. -/
theorem exists_equilibrium_iff_physical_excess_le [Fintype I] [Nonempty I]
    (R : ℝ) (w : J → ℝ) (a e : I → Form J) (K : I → ℝ) {p : Option J → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hpsum : ∑ k, p k = 1)
    (ha : ∀ i k, 0 < physical R w (a i) k)
    (he : ∀ i k, 0 ≤ toppedEndowment (physical R w (a i)) (physical R w (e i)) (K i) k) :
    (∃ y, IsEquilibrium (fun i ↦ physical R w (a i))
      (fun i ↦ toppedEndowment (physical R w (a i)) (physical R w (e i)) (K i)) p y) ↔
      ∀ k, physical R w (excessForm a e (coordinates R w p)) k ≤ 0 := by
  rw [exists_equilibrium_iff_signed_excess_le ha he hp hpsum]
  simp only [value_physical R w _ hpsum]
  apply forall_congr'
  intro k
  unfold excessForm
  rw [physical_sum]
  let x := coordinates R w p
  have h (i : I) :
      physical R w (fun l ↦ eval (e i) x / eval (a i) x * a i l - e i l) k =
        eval (e i) x / eval (a i) x * physical R w (a i) k - physical R w (e i) k := by
    change physical R w ((fun l ↦ eval (e i) x / eval (a i) x * a i l) - e i) k = _
    rw [physical_sub, physical_mul]
  simp only [x] at h
  simp only [h]

/-- The weighted coordinate constraint and its slack have a direct price interpretation. -/
theorem coordinate_slack {R : ℝ} {w : J → ℝ} (hw : ∀ j, 0 < w j)
    {p : Option J → ℝ} (hp : ∑ k, p k = 1) :
    R - ∑ j, w j * (coordinates R w p j - 1) = R * p none := by
  have hsum : p none + ∑ j, p (some j) = 1 := by simpa only [Fintype.sum_option] using hp
  have h (j : J) : w j * (coordinates R w p j - 1) = R * p (some j) := by
    unfold coordinates
    field_simp [(hw j).ne']
    ring
  simp_rw [h, ← Finset.mul_sum]
  linear_combination -R * hsum

/-- Support of the normalized prices corresponds to active coordinates and capacity.
The multiplier condition is the form used to analyze the boundary of the price simplex. -/
theorem physical_excess_le_iff_multiplier {R : ℝ} (hR : 0 < R)
    {w : J → ℝ} (hw : ∀ j, 0 < w j) {p : Option J → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hpsum : ∑ k, p k = 1) (f : Form J)
    (hWalras : eval f (coordinates R w p) = 0) :
    (∀ k, physical R w f k ≤ 0) ↔
      ∃ μ : ℝ, 0 ≤ μ ∧ (∀ j, f (some j) ≤ μ * w j) ∧
        (∀ j, 1 < coordinates R w p j → f (some j) = μ * w j) ∧
        ((∑ j, w j * (coordinates R w p j - 1)) < R → μ = 0) := by
  let base := eval f (fun _ ↦ 1)
  have hvalue : value p (physical R w f) = 0 := (value_physical R w f hpsum).trans hWalras
  have hactive (j : J) : 1 < coordinates R w p j ↔ 0 < p (some j) := by
    unfold coordinates
    simpa only [lt_add_iff_pos_right] using (mul_pos_iff_of_pos_left (div_pos hR (hw j)))
  have hslack : (∑ j, w j * (coordinates R w p j - 1)) < R ↔ 0 < p none := by
    have h := coordinate_slack (R := R) hw hpsum
    rw [← sub_pos, h]
    exact mul_pos_iff_of_pos_left hR
  have hterm (j : J) : physical R w f (some j) = base + R / w j * f (some j) := rfl
  have hnone : physical R w f none = base := by simp [physical, base]
  constructor
  · intro h
    let μ := -base / R
    have hbase : base ≤ 0 := by simpa only [hnone] using h none
    have hμ : 0 ≤ μ := div_nonneg (neg_nonneg.mpr hbase) hR.le
    have hprod (k : Option J) : p k * physical R w f k = 0 := by
      have hsum : ∑ k, -(p k * physical R w f k) = 0 := by
        rw [Finset.sum_neg_distrib]
        exact neg_eq_zero.mpr hvalue
      exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp k) (h k)))).mp hsum k
          (Finset.mem_univ k))
    refine ⟨μ, hμ, ?_, ?_, ?_⟩
    · intro j
      have hj := h (some j)
      rw [hterm] at hj
      apply (mul_le_mul_iff_right₀ (div_pos hR (hw j))).mp
      have he : (R / w j) * (μ * w j) = -base := by
        dsimp [μ]
        field_simp [(hw j).ne', hR.ne']
      rw [he]
      linarith
    · intro j hj
      have hz := (mul_eq_zero.mp (hprod (some j))).resolve_left ((hactive j).mp hj).ne'
      rw [hterm] at hz
      have he : (R / w j) * (μ * w j) = -base := by
        dsimp [μ]
        field_simp [(hw j).ne', hR.ne']
      apply mul_left_cancel₀ (div_pos hR (hw j)).ne'
      rw [he]
      linarith
    · intro hlt
      have hz := (mul_eq_zero.mp (hprod none)).resolve_left (hslack.mp hlt).ne'
      rw [hnone] at hz
      simp [μ, hz]
  · rintro ⟨μ, hμ, hle, heq, hz⟩
    have hprod (j : J) : p (some j) * physical R w f (some j) =
        p (some j) * (base + R * μ) := by
      by_cases hj : 0 < p (some j)
      · rw [hterm, heq j ((hactive j).mpr hj)]
        field_simp [(hw j).ne']
      · simp [le_antisymm (le_of_not_gt hj) (hp (some j))]
    have hb : p none * physical R w f none = p none * (base + R * μ) := by
      by_cases hn : 0 < p none
      · rw [hnone, hz (hslack.mpr hn), mul_zero, add_zero]
      · simp [le_antisymm (le_of_not_gt hn) (hp none)]
    have hbase : base + R * μ = 0 := by
      have hv : value p (physical R w f) = base + R * μ := by
        unfold value
        rw [Fintype.sum_option, hb]
        simp_rw [hprod]
        rw [← Finset.sum_mul, ← add_mul, ← Fintype.sum_option, hpsum, one_mul]
      exact hv.symm.trans hvalue
    intro k
    cases k with
    | none =>
      rw [hnone]
      linarith [mul_nonneg hR.le hμ]
    | some j =>
      rw [hterm]
      have hu := mul_le_mul_of_nonneg_left (hle j) (div_pos hR (hw j)).le
      have he : R / w j * (μ * w j) = R * μ := by field_simp [(hw j).ne']
      rw [he] at hu
      linarith

end ExactSettlement.Simplex
