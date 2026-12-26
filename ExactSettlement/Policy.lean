/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.Compiler
import Mathlib.Tactic

/-!
# The chart for one bilateral gift

Three policy registers pin the gift good's coordinate, the recipient's recipe cost,
and the value read by the arithmetic circuit. The actual gift contributes to just one
row. It will be implemented by a signed endowment moving between two households.
-/

@[expose] public section

open scoped BigOperators Classical
open Set ExactSettlement.Instructions ExactSettlement.Instructions.Circuit ExactSettlement.Boundary

namespace ExactSettlement.Policy

variable {P A : Type}

/-- Three policy coordinates and the registers of the arithmetic circuit. -/
abbrev Aux (A : Type) := Fin 3 ⊕ A

abbrev g {A : Type} : Aux A := .inl 0
abbrev h {A : Type} : Aux A := .inl 1
abbrev k {A : Type} : Aux A := .inl 2

/-- A circuit with one affine output for each primary equation. -/
structure Program (P A : Type) where
  code : Circuit (Option P) A
  output : P → Affine (Option P ⊕ A)

def Program.ofCompiled {B : ℝ} {f : P → MvPolynomial (Option P) ℚ}
    (c : ∀ i, Compiled B (f i)) : Program P (Compiled.FamilyRegisters c) :=
  ⟨Compiled.family c, Compiled.familyOutput c⟩

def inputs {R : Type*} (t : R) (x : P → R) : Option P → R := fun i ↦ i.elim t x

def actualInputs (s : State P (Aux A)) : Option P → ℝ := inputs (s.2.2 k - 3) s.2.1

def registerPlacement : Option P ⊕ A → Affine (P ⊕ Aux A)
  | .inl none => .add (.coordinate (.inr k)) (.constant (-3))
  | .inl (some j) => .coordinate (.inl j)
  | .inr j => .coordinate (.inr (.inr j))

theorem placement_real (s : State P (Aux A)) :
    (fun j ↦ (registerPlacement j).real (join s.2.1 s.2.2)) =
      join (actualInputs s) (s.2.2 ∘ Sum.inr) := by
  funext j
  rcases j with j | j
  · cases j <;>
      simp [registerPlacement, actualInputs, inputs, Affine.real, Affine.eval, sub_eq_add_neg]
  · rfl

/-- The fixed contributions to each chart row, before adding the gift in row `h`. -/
def Program.rows (c : Program P A) : (P ⊕ Aux A) → Row (P ⊕ Aux A)
  | .inl i => ⟨[⟨(c.output i).subst registerPlacement, true⟩], 0⟩
  | .inr (.inl i) => (![Row.affine (.constant 2),
      ⟨[⟨.add (.constant 3) (.scale (-1) (.coordinate (.inr k))), true⟩], 0⟩,
      ⟨[⟨.add (.coordinate (.inr h)) (.constant (-3)), true⟩], 0⟩] :
        Fin 3 → Row (P ⊕ Aux A)) i
  | .inr (.inr j) => (c.code.row j).subst registerPlacement

noncomputable def Program.primary (c : Program P A) (s : State P (Aux A)) (i : P) : ℝ :=
  (c.rows (.inl i)).excess (join s.2.1 s.2.2) (s.2.1 i)

noncomputable def Program.auxiliary (c : Program P A) (s : State P (Aux A)) (j : Aux A) : ℝ :=
  (c.rows (.inr j)).excess (join s.2.1 s.2.2) (s.2.2 j) +
    if j = h then s.1 * (s.2.2 g - 1) / Row.denominator true (s.2.2 h) else 0

theorem Program.continuous_primary (c : Program P A) : Continuous c.primary := by
  apply continuous_pi
  intro i
  unfold Program.primary
  refine (c.rows (.inl i)).continuous_excess.comp ((continuous_pi fun j ↦ ?_).prodMk ?_)
  · cases j
    · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
    · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)

theorem Program.continuous_auxiliary (c : Program P A) : Continuous c.auxiliary := by
  apply continuous_pi
  intro j
  unfold Program.auxiliary
  apply Continuous.add
  · refine (c.rows (.inr j)).continuous_excess.comp ((continuous_pi fun k' ↦ ?_).prodMk ?_)
    · cases k'
      · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
      · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
    · exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  · split_ifs
    · unfold Row.denominator
      apply Continuous.div (by fun_prop) (by fun_prop)
      intro s
      exact (show 0 < max 1 (s.2.2 h) + 1 by linarith [le_max_left (1 : ℝ) (s.2.2 h)]).ne'
    · exact continuous_const

theorem Program.primary_eq (c : Program P A) (s : State P (Aux A)) (i : P)
    (hi : 1 ≤ s.2.1 i) :
    c.primary s i = (c.output i).real (join (actualInputs s) (s.2.2 ∘ Sum.inr)) /
      (1 + s.2.1 i) := by
  unfold Program.primary Program.rows Row.excess
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Rat.cast_zero]
  unfold Affine.real
  rw [Affine.eval_subst]
  change _ = (c.output i).real _ / _
  change (c.output i).real (fun j ↦ (registerPlacement j).real (join s.2.1 s.2.2)) / _ = _
  rw [placement_real, Row.denominator, max_eq_right hi]
  simp [add_comm (s.2.1 i) 1]

theorem Program.auxiliary_g (c : Program P A) (s : State P (Aux A)) (hg : 1 ≤ s.2.2 g) :
    c.auxiliary s g = Gates.affineExcess 2 (s.2.2 g) := by
  change (Row.affine (.constant 2)).excess (join s.2.1 s.2.2) (s.2.2 g) +
    (if (g : Aux A) = h then _ else 0) = _
  rw [Row.excess_affine _ _ hg]
  norm_num [g, h, Affine.real, Affine.eval]

theorem Program.auxiliary_h (c : Program P A) (s : State P (Aux A)) (hh : 1 ≤ s.2.2 h) :
    c.auxiliary s h = Gates.policyLeft (3 + s.1 * (s.2.2 g - 1)) (s.2.2 h) (s.2.2 k) := by
  change (Row.excess ⟨[⟨.add (.constant 3) (.scale (-1) (.coordinate (.inr k))), true⟩], 0⟩
    (join s.2.1 s.2.2) (s.2.2 h)) +
    (if (h : Aux A) = h then _ else 0) = _
  simp [Row.excess, Row.denominator, max_eq_right hh, Affine.real, Affine.eval,
    Gates.policyLeft, add_comm (s.2.2 h) 1, sub_eq_add_neg, add_div]
  ring

theorem Program.auxiliary_k (c : Program P A) (s : State P (Aux A)) (hk : 1 ≤ s.2.2 k) :
    c.auxiliary s k = Gates.policyRight (s.2.2 h) (s.2.2 k) := by
  change (Row.excess ⟨[⟨.add (.coordinate (.inr h)) (.constant (-3)), true⟩], 0⟩
    (join s.2.1 s.2.2) (s.2.2 k)) +
    (if (k : Aux A) = h then _ else 0) = _
  simp [k, h, Row.excess, Row.denominator, max_eq_right hk, Affine.real, Affine.eval,
    Gates.policyRight, add_comm (s.2.2 k) 1, sub_eq_add_neg]

@[simp] theorem Program.auxiliary_register (c : Program P A) (s : State P (Aux A)) (j : A) :
    c.auxiliary s (.inr j) = c.code.eval (actualInputs s) (s.2.2 ∘ Sum.inr) j := by
  unfold Program.auxiliary Program.rows Circuit.eval
  rw [Row.excess_subst, placement_real]
  simp [h, Function.comp_def]

noncomputable def Program.run (c : Program P A) (t : ℝ) (x : P → ℝ) : Aux A → ℝ :=
  join (![2, 3, 3 + t] : Fin 3 → ℝ) (c.code.run (inputs t x))

@[simp] theorem Program.inputs_run (c : Program P A) (t : ℝ) (x : P → ℝ) :
    actualInputs (t, x, c.run t x) = inputs t x := by
  funext j
  cases j
  · simp [actualInputs, inputs, Program.run, k]
  · rfl

private theorem primary_upper [Fintype P] {R : ℝ} {s : State P (Aux A)}
    (hp : ∀ i, 1 ≤ s.2.1 i) (huse : primaryUse s ≤ R) (i : P) : s.2.1 i ≤ 1 + R := by
  have hu : s.2.1 i - 1 ≤ primaryUse s :=
    Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hp j)) (Finset.mem_univ i)
  linarith

private theorem actual_box [Fintype P] {R : ℝ} (hR : 0 ≤ R)
    {s : State P (Aux A)} (hp : ∀ i, 1 ≤ s.2.1 i) (huse : primaryUse s ≤ R)
    (hk₁ : 1 ≤ s.2.2 k) (hk₄ : s.2.2 k ≤ 4) :
    InBox (R + 2) (actualInputs s) := by
  intro j
  cases j with
  | none =>
    change |s.2.2 k - 3| ≤ R + 2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | some i =>
    change |s.2.1 i| ≤ R + 2
    have hu := primary_upper hp huse i
    rw [abs_of_nonneg (by linarith [hp i])]
    linarith

theorem ideal_box {R : ℝ} (hR : 0 ≤ R) {t : ℝ} (ht : t ∈ Icc 0 1)
    {x : P → ℝ} (hx : ∀ i, 1 ≤ x i) (hxu : ∀ i, x i ≤ 1 + R) :
    InBox (R + 2) (inputs t x) := by
  intro j
  cases j with
  | none => change |t| ≤ R + 2; rw [abs_of_nonneg ht.1]; linarith [ht.2]
  | some i => change |x i| ≤ R + 2; rw [abs_of_nonneg (by linarith [hx i])]; linarith [hxu i]

theorem Program.policy_bounds (c : Program P A) {s : State P (Aux A)} {μ : ℝ}
    (ht : s.1 ∈ Icc 0 1) (hy : ∀ j, 1 ≤ s.2.2 j) (hm : 0 ≤ μ)
    (hs : ∀ j, Gates.SatisfiesMultiplier (s.2.2 j) (c.auxiliary s j) μ) :
    s.2.2 g ≤ 2 ∧ s.2.2 h ≤ 23 ∧ s.2.2 k ≤ 4 := by
  have hg := Gates.affine_bound (by norm_num : (1 : ℝ) ≤ 2) hm
    (by simpa only [c.auxiliary_g s (hy g)] using hs g)
  have hprod : s.1 * (s.2.2 g - 1) ≤ 1 := by
    have h := mul_le_mul ht.2 (show s.2.2 g - 1 ≤ 1 by linarith)
      (sub_nonneg.mpr (hy g)) zero_le_one
    simpa using h
  have hhk := Gates.policy_bounded (by linarith : 3 + s.1 * (s.2.2 g - 1) ≤ 4) (hy h) (hy k) hm
    (by simpa only [c.auxiliary_h s (hy h)] using hs h)
    (by simpa only [c.auxiliary_k s (hy k)] using hs k)
  exact ⟨hg, hhk⟩

theorem Program.exact_policy (c : Program P A) {s : State P (Aux A)} (ht : s.1 ∈ Icc 0 1)
    (hy : ∀ j, 1 ≤ s.2.2 j)
    (hs : ∀ j, Gates.SatisfiesMultiplier (s.2.2 j) (c.auxiliary s j) 0) :
    s.2.2 g = 2 ∧ s.2.2 h = 3 ∧ s.2.2 k = 3 + s.1 := by
  have hg := Gates.affine_exact (by norm_num : (1 : ℝ) < 2) (hy g)
    (by simpa only [c.auxiliary_g s (hy g)] using hs g)
  have hh := hs h
  rw [c.auxiliary_h s (hy h), hg] at hh
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at hh
  exact ⟨hg, Gates.policy_exact (by linarith [ht.1]) (hy h) hh
    (by simpa only [c.auxiliary_k s (hy k)] using hs k)⟩

theorem Program.run_rat (c : Program P A) (t : ℚ) (x : P → ℚ) (j : Aux A) :
    ∃ q : ℚ, (q : ℝ) = c.run t (fun i ↦ (x i : ℝ)) j := by
  cases j with
  | inl j =>
    fin_cases j
    · exact ⟨2, by norm_num [Program.run, join]⟩
    · exact ⟨3, by norm_num [Program.run, join]⟩
    · exact ⟨3+t, by push_cast; rfl⟩
  | inr j =>
    let w := inputs t x
    have hw : (fun i ↦ (w i : ℝ)) = inputs (t : ℝ) (fun i ↦ (x i : ℝ)) := by
      funext i
      cases i <;> rfl
    exact ⟨_, ((c.code.run_rat w j).symm).trans (by rw [hw]; rfl)⟩

theorem Program.run_interior (c : Program P A) {R : ℝ} (hc : c.code.Valid (R + 2))
    {t : ℝ} (ht : t ∈ Icc 0 1) {x : P → ℝ} (hx : InBox (R + 2) (inputs t x))
    (j : Aux A) : 1 < c.run t x j := by
  cases j with
  | inl i =>
    fin_cases i
    · norm_num [Program.run]
    · norm_num [Program.run]
    · change 1 < 3 + t; linarith [ht.1]
  | inr i => exact hc.intended_interior _ hx i

theorem Program.run_clears (c : Program P A) {R : ℝ} (hc : c.code.Valid (R + 2))
    {t : ℝ} (ht : t ∈ Icc 0 1) {x : P → ℝ} (hx : InBox (R + 2) (inputs t x))
    (j : Aux A) : c.auxiliary (t, x, c.run t x) j = 0 := by
  have hpos (j : Aux A) := (run_interior c hc ht hx j).le
  cases j with
  | inl i =>
    fin_cases i
    · change c.auxiliary (t, x, c.run t x) g = 0
      rw [c.auxiliary_g _ (hpos g)]
      norm_num [Gates.affineExcess, Program.run, g]
    · change c.auxiliary (t, x, c.run t x) h = 0
      rw [c.auxiliary_h _ (hpos h)]
      change Gates.policyLeft (3 + t * (2 - 1)) 3 (3 + t) = 0
      norm_num [Gates.policyLeft]
    · change c.auxiliary (t, x, c.run t x) k = 0
      rw [c.auxiliary_k _ (hpos k)]
      change Gates.policyRight 3 (3 + t) = 0
      simp [Gates.policyRight]
  | inr i =>
    rw [auxiliary_register, inputs_run]
    exact hc.intended_clears _ hx i


/-- A correctly compiled polynomial field has precisely the two required branches. -/
theorem Program.chart [Fintype P] [Fintype A] (c : Program P A)
    {R : ℝ} (hR : 7 * (Fintype.card P : ℝ) < R) (hR8 : 7 ≤ R)
    (hc : c.code.Valid (R + 2)) {H : ℝ → (P → ℝ) → ℝ}
    (hH : ∀ t x, 0 ≤ H t x)
    (hHbox : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → ∀ i, x i ∈ Icc 2 8)
    (houtput : ∀ t x, InBox (R + 2) (inputs t x) → ∀ i,
      (c.output i).real (join (inputs t x) (c.code.run (inputs t x))) =
        (5 - x i) * H t x) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ s μ,
      FeasibleChart R c.primary c.auxiliary ε s μ ↔
        s.1 ∈ Icc 0 1 ∧ (H s.1 s.2.1 = 0 ∨ s.2.1 = fun _ ↦ 5) ∧
          s.2.2 = c.run s.1 s.2.1 ∧ μ = 0 := by
  let B := R + 2
  have hR₀ : 0 ≤ R := by linarith
  obtain ⟨C, _, hC⟩ := hc.bounded
  let E := max 23 C
  have hE : 1 ≤ E := (by norm_num : (1 : ℝ) ≤ 23).trans (le_max_left _ _)
  apply exists_chart_characterization hR hE c.continuous_primary hH hHbox
    c.continuous_auxiliary c.run
  · intro s ht hp huse hy i
    have hb : InBox B (inputs s.1 s.2.1) :=
      ideal_box (R := R) hR₀ ht hp (primary_upper hp huse)
    rw [c.primary_eq s i (hp i), hy]
    have hs : actualInputs s = inputs s.1 s.2.1 := by
      funext j
      cases j
      · simp [actualInputs, inputs, hy, Program.run, k]
      · rfl
    rw [hs]
    have hy' : c.run s.1 s.2.1 ∘ Sum.inr = c.code.run (inputs s.1 s.2.1) := rfl
    rw [hy', houtput _ _ hb i]
    unfold primaryExcess
    ring
  · intro ε hε _ s μ hs j
    have huse : primaryUse s ≤ R := by
      have ha : 0 ≤ auxiliaryUse s :=
        Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hs.auxiliary_ge i)
      linarith [hs.capacity, mul_nonneg hε.le ha]
    obtain ⟨hg, hh, hk⟩ := c.policy_bounds hs.gift hs.auxiliary_ge
      (mul_nonneg hs.multiplier_nonneg hε.le) hs.auxiliary
    have hb := actual_box hR₀ hs.primary_ge huse (hs.auxiliary_ge k) hk
    cases j with
    | inl i =>
      fin_cases i
      · exact hg.trans ((by norm_num : (2 : ℝ) ≤ 23).trans (le_max_left _ _))
      · exact hh.trans (le_max_left _ _)
      · exact hk.trans ((by norm_num : (4 : ℝ) ≤ 23).trans (le_max_left _ _))
    | inr i =>
      have hsol : c.code.Solves (actualInputs s) (s.2.2 ∘ Sum.inr) (μ * ε) :=
        fun i ↦ ⟨hs.auxiliary_ge (.inr i), by simpa using hs.auxiliary (.inr i)⟩
      exact (hC _ hb _ _ (mul_nonneg hs.multiplier_nonneg hε.le) hsol i).trans (le_max_right _ _)
  · intro s ht hx huse hy hsol
    obtain ⟨hg, hh, hk⟩ := c.exact_policy ht hy hsol
    have hin : actualInputs s = inputs s.1 s.2.1 := by
      funext j
      cases j
      · simp [actualInputs, inputs, hk]
      · rfl
    have hS : c.code.Solves (actualInputs s) (s.2.2 ∘ Sum.inr) 0 :=
      fun j ↦ ⟨hy (.inr j), by simpa using hsol (.inr j)⟩
    have hb : InBox B (actualInputs s) := hin.symm ▸
      ideal_box (R := R) hR₀ ht hx (primary_upper hx huse)
    have he := hc.unique _ hb _ hS
    rw [hin] at he
    funext j
    cases j with
    | inl i =>
      fin_cases i
      · exact hg
      · exact hh
      · exact hk
    | inr i => exact congrFun he i
  · intro t ht x hx j
    have hb : InBox B (inputs t x) := ideal_box (R := R) hR₀ ht
      (fun i ↦ by linarith [(hx i).1]) (fun i ↦ by linarith [(hx i).2])
    refine ⟨⟨(c.run_interior hc ht hb j).le, ?_⟩, c.run_clears hc ht hb j⟩
    cases j with
    | inl i =>
      fin_cases i
      · exact (by norm_num : (2 : ℝ) ≤ 23).trans (le_max_left _ _)
      · exact (by norm_num : (3 : ℝ) ≤ 23).trans (le_max_left _ _)
      · change 3 + t ≤ E
        exact (show 3 + t ≤ 23 by linarith [ht.2]).trans (le_max_left _ _)
    | inr i =>
      exact (hC _ hb _ 0 le_rfl (hc.solves_run hb) i).trans (le_max_right _ _)

end ExactSettlement.Policy
