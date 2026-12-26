/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Simplex
public import ExactSettlement.Boundary
import Mathlib.Tactic

/-!
# Assembly lemmas for the fixed-market construction

A single household with the constant recipe cancels the aggregate linear parts of the
signed endowments. A coordinate form implements a transfer at one physical good. The final
lemmas isolate the sign argument for the primary coordinates once the arithmetic
instructions have evaluated the nonnegative polynomial.
-/

@[expose] public section

open scoped BigOperators

namespace ExactSettlement.Simplex

variable {J I : Type*} [Fintype J] [Fintype I]

/-- A unit constant affine recipe. -/
def constantRecipe : Form J := fun k ↦ k.elim 1 (fun _ ↦ 0)

/-- The form for the physical good attached to coordinate `j`, before changing its units. -/
noncomputable def coordinateTransfer (j : J) : Form J := by
  classical
  exact fun k ↦ k.elim (-1) (fun l ↦ if l = j then 1 else 0)

theorem eval_coordinateTransfer (j : J) (x : J → ℝ) :
    eval (coordinateTransfer j) x = x j - 1 := by
  classical
  unfold coordinateTransfer eval
  simp only [Option.elim_none, Option.elim_some, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

open scoped Classical in
/-- The coordinate form is supported on its single physical good at the simplex vertices. -/
theorem physical_coordinateTransfer (R : ℝ) (w : J → ℝ) (j : J) (k : Option J) :
    physical R w (coordinateTransfer j) k =
      (if _ : k = some j then R / w j else 0) := by
  classical
  cases k with
  | none => simp [physical, eval_coordinateTransfer]
  | some k =>
    by_cases h : k = j
    · subst k
      simp [physical, eval_coordinateTransfer, coordinateTransfer]
    · simp [physical, eval_coordinateTransfer, coordinateTransfer, h]

open scoped Classical in
/-- After rescaling the coordinate good by `w j / R`, a unit coefficient changes just
that good by one physical unit. -/
theorem physical_coordinateTransfer_scaled {R : ℝ} (hR : R ≠ 0) (w : J → ℝ)
    (j : J) (hw : w j ≠ 0) (k : Option J) :
    (if _ : k = some j then w j / R else 1) * physical R w (coordinateTransfer j) k =
      (if _ : k = some j then 1 else 0) := by
  classical
  rw [physical_coordinateTransfer]
  by_cases hk : k = some j
  · simp [hk, hR, hw, mul_comm]
  · simp [hk]

/-- The correction household can be held fixed if the signed endowments' total linear part
does not depend on the gift. The adjusted excess is the sum of the prescribed fractions
plus a fixed intercept in each coordinate. -/
theorem excessForm_add_constant_recipe
    (a e : I → Form J) (totals offset : J → ℝ) (x : J → ℝ)
    (h : ∀ j, (∑ i, e i (some j)) = totals j) (j : J) :
    excessForm
        (fun i : Option I ↦ i.elim constantRecipe a)
        (fun i : Option I ↦ i.elim (fun k ↦ k.elim 0 (fun l ↦ -totals l - offset l)) e)
        x (some j) =
      (∑ i, (eval (e i) x / eval (a i) x) * a i (some j)) + offset j := by
  unfold excessForm
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, constantRecipe, mul_zero, zero_sub,
    Finset.sum_sub_distrib, h]
  ring

end ExactSettlement.Simplex

namespace ExactSettlement.Boundary

variable {P A : Type*}

/-- The primary excess used after the auxiliary instructions have evaluated the equation. -/
noncomputable def primaryExcess (F X : ℝ) : ℝ := -(X - 5) * F / (1 + X)

/-- If a nonnegative equation can vanish only when each primary coordinate is in `[2,8]`,
a top-face state with capacity above `7 * card P` has a negative active primary excess. -/
theorem primary_negative_on_full_capacity [Fintype P] {R F : ℝ} {s : State P A}
    (hR : 7 * (Fintype.card P : ℝ) < R) (huse : primaryUse s = R)
    (hF : 0 ≤ F) (hzero : F = 0 → ∀ i, s.2.1 i ≤ 8) :
    ∃ i, 1 < s.2.1 i ∧ primaryExcess F (s.2.1 i) < 0 := by
  have hi : ∃ i, 8 < s.2.1 i := by
    by_contra! hle
    have hsum : primaryUse s ≤ (Fintype.card P : ℝ) * 7 := by
      unfold primaryUse
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := (Finset.univ : Finset P))
          (fun i _ ↦ (show s.2.1 i - 1 ≤ (7 : ℝ) by linarith [hle i])))
    linarith
  obtain ⟨i, hi⟩ := hi
  have hFpos : 0 < F := lt_of_le_of_ne hF
    (fun he ↦ (not_le_of_gt hi) (hzero he.symm i))
  refine ⟨i, by linarith, ?_⟩
  unfold primaryExcess
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hFpos) (by linarith)

/-- With slack, no primary coordinate can be on its lower face. Both the intended reversal
and the ordinary branch satisfy the primary zero equations. -/
theorem primary_zero_of_multiplier_zero {F : ℝ} {s : State P A}
    (hF : 0 ≤ F) (hlower : ∀ i, 1 ≤ s.2.1 i)
    (hzero : F = 0 → ∀ i, 2 ≤ s.2.1 i)
    (h : ∀ i, Gates.SatisfiesMultiplier (s.2.1 i) (primaryExcess F (s.2.1 i)) 0) :
    (∀ i, 1 < s.2.1 i) ∧ (∀ i, (s.2.1 i - 5) * F = 0) := by
  have hint (i : P) : 1 < s.2.1 i := by
    by_contra! hi
    have h1 := le_antisymm hi (hlower i)
    have hFpos : 0 < F := lt_of_le_of_ne hF (fun he ↦ by linarith [hzero he.symm i])
    have hpos : 0 < primaryExcess F (s.2.1 i) := by
      rw [h1]
      unfold primaryExcess
      positivity
    exact (not_lt_of_ge (h i).1) hpos
  refine ⟨hint, fun i ↦ ?_⟩
  have hz := (h i).2 (hint i)
  have hden : 1 + s.2.1 i ≠ 0 := by linarith [hint i]
  unfold primaryExcess at hz
  have he := (div_eq_iff hden).mp hz
  linarith


/-- The primary excess extended continuously outside the economically relevant region. -/
noncomputable def chartPrimaryExcess {P A : Type*} (H : ℝ → (P → ℝ) → ℝ)
    (s : State P A) (i : P) : ℝ :=
  -(s.2.1 i - 5) * H s.1 s.2.1 / (1 + max 1 (s.2.1 i))

theorem chartPrimaryExcess_eq {P A : Type*} {H : ℝ → (P → ℝ) → ℝ}
    {s : State P A} {i : P} (hi : 1 ≤ s.2.1 i) :
    chartPrimaryExcess H s i = primaryExcess (H s.1 s.2.1) (s.2.1 i) := by
  simp only [chartPrimaryExcess, primaryExcess, max_eq_right hi]

/-- Complementarity on the entire price simplex, allowing slack capacity. -/
structure FeasibleChart [Fintype P] [Fintype A] (R : ℝ)
    (F : State P A → P → ℝ) (G : State P A → A → ℝ)
    (ε : ℝ) (s : State P A) (μ : ℝ) : Prop where
  gift : s.1 ∈ Set.Icc 0 1
  primary_ge : ∀ i, 1 ≤ s.2.1 i
  auxiliary_ge : ∀ j, 1 ≤ s.2.2 j
  capacity_le : primaryUse s + ε * auxiliaryUse s ≤ R
  multiplier_nonneg : 0 ≤ μ
  primary : ∀ i, Gates.SatisfiesMultiplier (s.2.1 i) (F s i) μ
  auxiliary : ∀ j, Gates.SatisfiesMultiplier (s.2.2 j) (G s j) (μ * ε)
  slack : primaryUse s + ε * auxiliaryUse s < R → μ = 0

open scoped Topology

/-- If the finite auxiliary instructions satisfy their bound, exactness, and evaluation
properties, all chart solutions are precisely the intended ordinary and reversal solutions
for small positive auxiliary weight. This statement is conditional on building those
instructions for the supplied polynomial. -/
theorem exists_chart_characterization [Fintype P] [Fintype A] {R B : ℝ}
    (hR : 7 * (Fintype.card P : ℝ) < R) (hB : 1 ≤ B)
    {H : ℝ → (P → ℝ) → ℝ} (hH : Continuous fun s : ℝ × (P → ℝ) ↦ H s.1 s.2)
    (hHnonneg : ∀ t x, 0 ≤ H t x)
    (hHbox : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, H t x = 0 → ∀ i, x i ∈ Set.Icc 2 8)
    {G : State P A → A → ℝ} (hG : Continuous G)
    (run : ℝ → (P → ℝ) → (A → ℝ))
    (hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s μ,
      OnUpperFace R (chartPrimaryExcess H) G ε s μ → ∀ j, s.2.2 j ≤ B)
    (hexact : ∀ s : State P A, s.1 ∈ Set.Icc 0 1 → (∀ i, 1 ≤ s.2.1 i) →
      (∀ j, 1 ≤ s.2.2 j) → (∀ j, Gates.SatisfiesMultiplier (s.2.2 j) (G s j) 0) →
      s.2.2 = run s.1 s.2.1)
    (hrun : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (∀ i : P, x i ∈ Set.Icc 2 8) →
      ∀ j : A, run t x j ∈ Set.Icc 1 B ∧ G (t, x, run t x) j = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ s μ,
      FeasibleChart R (chartPrimaryExcess H) G ε s μ ↔
        s.1 ∈ Set.Icc 0 1 ∧ (H s.1 s.2.1 = 0 ∨ s.2.1 = fun _ ↦ 5) ∧
          s.2.2 = run s.1 s.2.1 ∧ μ = 0 := by
  have hRpos : 0 < R := lt_of_le_of_lt (by positivity) hR
  have hF : Continuous (chartPrimaryExcess (A := A) H) := by
    apply continuous_pi
    intro i
    have hcont : Continuous (fun s : State P A ↦ H s.1 s.2.1) :=
      hH.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    unfold chartPrimaryExcess
    exact Continuous.div (by fun_prop) (by fun_prop) fun s ↦
      (by linarith [le_max_left (1 : ℝ) (s.2.1 i)] : 0 < 1 + max 1 (s.2.1 i)).ne'
  obtain ⟨η, hη, hexclude⟩ :=
    exists_upper_face_exclusion hRpos hB hF hG hbound
      (fun s ht hx _ hu _ ↦ by
        obtain ⟨i, hi, hneg⟩ := primary_negative_on_full_capacity hR hu
          (hHnonneg s.1 s.2.1) (fun h i ↦ (hHbox s.1 ht s.2.1 h i).2)
        exact ⟨i, hi, (chartPrimaryExcess_eq (hx i)).symm ▸ hneg⟩)
  let C : ℝ := (Fintype.card A : ℝ) * (B - 1)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (by linarith)
  let δ := (R - 7 * (Fintype.card P : ℝ)) / (2 * (1 + C))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hR) (by positivity)
  refine ⟨min η δ, lt_min hη hδ, ?_⟩
  intro ε hε hεle s μ
  constructor
  · intro h
    have hslack : primaryUse s + ε * auxiliaryUse s < R :=
      lt_of_le_of_ne h.capacity_le (fun htop ↦
        hexclude ε hε (hεle.trans (min_le_left _ _)) s μ
          ⟨h.gift, h.primary_ge, h.auxiliary_ge, htop, h.multiplier_nonneg, h.primary, h.auxiliary⟩)
    have hμ := h.slack hslack
    have haux (j : A) : Gates.SatisfiesMultiplier (s.2.2 j) (G s j) 0 := by
      simpa [hμ] using h.auxiliary j
    have hp (i : P) : Gates.SatisfiesMultiplier (s.2.1 i)
        (primaryExcess (H s.1 s.2.1) (s.2.1 i)) 0 := by
      simpa [hμ, chartPrimaryExcess_eq (h.primary_ge i)] using h.primary i
    have hzeros := (primary_zero_of_multiplier_zero (hHnonneg s.1 s.2.1) h.primary_ge
      (fun h0 i ↦ (hHbox s.1 h.gift s.2.1 h0 i).1) hp).2
    refine ⟨h.gift, ?_, hexact s h.gift h.primary_ge h.auxiliary_ge haux, hμ⟩
    by_cases h0 : H s.1 s.2.1 = 0
    · exact Or.inl h0
    · exact Or.inr (funext fun i ↦ sub_eq_zero.mp ((mul_eq_zero.mp (hzeros i)).resolve_right h0))
  · rintro ⟨ht, hbranch, hy, rfl⟩
    have hx (i : P) : s.2.1 i ∈ Set.Icc (2 : ℝ) 8 := by
      rcases hbranch with h0 | h5
      · exact hHbox s.1 ht s.2.1 h0 i
      · simp [h5]
        norm_num
    have hya (j : A) := (hrun s.1 ht s.2.1 hx j).1
    have hG0 (j : A) : G s j = 0 := by
      have hs : s = (s.1, s.2.1, run s.1 s.2.1) := Prod.ext rfl (Prod.ext rfl hy)
      exact hs ▸ (hrun s.1 ht s.2.1 hx j).2
    have hprim : primaryUse s ≤ 7 * (Fintype.card P : ℝ) := by
      unfold primaryUse
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset P))
        (fun i _ ↦ (show s.2.1 i - 1 ≤ (7 : ℝ) by linarith [(hx i).2]))
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using h
    have haux : auxiliaryUse s ≤ C := by
      unfold auxiliaryUse C
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset A))
        (fun j _ ↦ sub_le_sub_right (show s.2.2 j ≤ B by rw [hy]; exact (hya j).2) 1)
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
    have hεC : ε * auxiliaryUse s ≤ (R - 7 * (Fintype.card P : ℝ)) / 2 := by
      have hh := mul_le_mul_of_nonneg_left haux hε.le
      refine hh.trans ((mul_le_mul_of_nonneg_right (hεle.trans (min_le_right _ _)) hC).trans ?_)
      have hb := mul_le_mul_of_nonneg_left (show C ≤ 1 + C by linarith) hδ.le
      convert hb using 1
      unfold δ
      field_simp [(by linarith : 1 + C ≠ 0)]
    refine ⟨ht, fun i ↦ by linarith [(hx i).1], fun j ↦ by rw [hy]; exact (hya j).1,
      by linarith, le_rfl, ?_, ?_, fun _ ↦ rfl⟩
    · intro i
      have hi : 1 ≤ s.2.1 i := by linarith [(hx i).1]
      have hf : chartPrimaryExcess H s i = 0 := by
        rw [chartPrimaryExcess_eq hi]
        rcases hbranch with h0 | h5
        · simp [primaryExcess, h0]
        · simp [primaryExcess, h5]
      simp [Gates.SatisfiesMultiplier, hf]
    · intro j
      simp [Gates.SatisfiesMultiplier, hG0]

end ExactSettlement.Boundary
