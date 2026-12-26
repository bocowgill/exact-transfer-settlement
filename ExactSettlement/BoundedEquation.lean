/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic

/-!
# A bounded equation for the transfer construction

The distinguished variable `b` equals the gift `t` on this branch. Over the reals the branch
is always nonempty. Over the rationals and at positive gifts, it is nonempty precisely when
the supplied polynomial has a rational witness at that gift.
-/

@[expose] public section

open scoped BigOperators

namespace ExactSettlement.BoundedEquation

variable {J R : Type*} [Fintype J]

/-- Variables of the bounded branch. The four coordinates `s` absorb unused squared radius. -/
structure Point (J R : Type*) where
  b : R
  v : R
  w : R
  y : J → R
  s : Fin 4 → R
  z : R

/-- A degree bound for homogenizing the witness variables, leaving the gift variable alone. -/
noncomputable def witnessDegree (P : MvPolynomial (Option J) ℚ) : ℕ :=
  1 + ∑ α ∈ P.support, ∑ j, α (some j)

private theorem witnessDegree_pos (P : MvPolynomial (Option J) ℚ) : 0 < witnessDegree P := by
  unfold witnessDegree
  omega

private theorem exponent_le_degree (P : MvPolynomial (Option J) ℚ) {α : Option J →₀ ℕ}
    (hα : α ∈ P.support) : (∑ j, α (some j)) ≤ witnessDegree P :=
  (Finset.single_le_sum (fun β _ ↦ Nat.zero_le (∑ j, β (some j))) hα).trans
    (Nat.le_add_left _ _)

/-- Homogenization in the witness coordinates, with the rational gift as a separate input. -/
noncomputable def homogeneous [CommRing R] (f : ℚ →+* R)
    (P : MvPolynomial (Option J) ℚ) (t : R) (y : J → R) (q : R) : R :=
  ∑ α ∈ P.support, f (P.coeff α) * t ^ α none * (∏ j, y j ^ α (some j)) *
    q ^ (witnessDegree P - ∑ j, α (some j))

theorem homogeneous_scale [CommRing R] (f : ℚ →+* R) (P : MvPolynomial (Option J) ℚ)
    (t : R) (r : J → R) (q : R) :
    homogeneous f P t (fun j ↦ q * r j) q =
      q ^ witnessDegree P * P.eval₂ f (Option.elim · t r) := by
  rw [homogeneous, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hprod : (∏ j : Option J, (Option.elim j t r) ^ α j) =
      t ^ α none * ∏ j, r j ^ α (some j) := by
    rw [Fintype.prod_option]
    rfl
  rw [hprod]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc
    _ = (f (P.coeff α) * (t ^ α none * ∏ j, r j ^ α (some j))) *
        (q ^ (witnessDegree P - ∑ j, α (some j)) * q ^ (∑ j, α (some j))) := by ring
    _ = _ := by
      rw [← pow_add, Nat.sub_add_cancel (exponent_le_degree P hα), mul_comm]

/-- The three zero equations for the bounded branch, expressed without division. -/
def IsZero [CommRing R] (f : ℚ →+* R) (P : MvPolynomial (Option J) ℚ)
    (M t : R) (d : Point J R) : Prop :=
  d.b = t ∧
    (d.v - 2 * d.b) ^ 2 + (d.w - 2 * d.b) ^ 2 + (∑ j, d.y j ^ 2) +
      (∑ i, d.s i ^ 2) = d.b ^ 2 ∧
    (homogeneous f P t d.y (d.v ^ 2 - 2 * d.w ^ 2)) ^ 2 = 2 * M ^ 2 * d.z ^ 2

/-- A single nonnegative equation equivalent to the three defining constraints. -/
noncomputable def equation [CommRing R] (f : ℚ →+* R) (P : MvPolynomial (Option J) ℚ)
    (M t : R) (d : Point J R) : R :=
  (d.b - t) ^ 2 +
    ((d.v - 2 * d.b) ^ 2 + (d.w - 2 * d.b) ^ 2 + (∑ j, d.y j ^ 2) +
      (∑ i, d.s i ^ 2) - d.b ^ 2) ^ 2 +
    ((homogeneous f P t d.y (d.v ^ 2 - 2 * d.w ^ 2)) ^ 2 - 2 * M ^ 2 * d.z ^ 2) ^ 2

theorem equation_nonneg [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (f : ℚ →+* R) (P : MvPolynomial (Option J) ℚ) (M t : R) (d : Point J R) :
    0 ≤ equation f P M t d := by
  unfold equation
  positivity

theorem equation_eq_zero_iff [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (f : ℚ →+* R) (P : MvPolynomial (Option J) ℚ) (M t : R) (d : Point J R) :
    equation f P M t d = 0 ↔ IsZero f P M t d := by
  unfold equation IsZero
  have h (x y z : R) : x ^ 2 + y ^ 2 + z ^ 2 = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
    rw [add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sq_nonneg z),
      add_eq_zero_iff_of_nonneg (sq_nonneg x) (sq_nonneg y)]
    simp [and_assoc]
  rw [h]
  simp only [sub_eq_zero]

/-- Some real zero always exists on the branch when the normalization constant is positive. -/
theorem exists_real_zero (P : MvPolynomial (Option J) ℚ) {M t : ℝ} (hM : 0 < M) :
    ∃ d, IsZero (Rat.castHom ℝ) P M t d := by
  let h := homogeneous (Rat.castHom ℝ) P t (fun _ ↦ 0) ((2 * t) ^ 2 - 2 * (2 * t) ^ 2)
  refine ⟨⟨t, 2 * t, 2 * t, fun _ ↦ 0, ![t, 0, 0, 0], h / (M * Real.sqrt 2)⟩, rfl, ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
  · change h ^ 2 = 2 * M ^ 2 * (h / (M * Real.sqrt 2)) ^ 2
    have h₂ : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [congrArg (fun u : ℝ ↦ h ^ 2 * M ^ 2 * u) h₂]

private theorem rat_sq_eq_two_mul_sq {x y : ℚ} (h : x ^ 2 = 2 * y ^ 2) :
    x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hn
    have hns : ¬IsSquare (2 : ℚ) := by norm_num
    apply hns
    refine ⟨x / y, ?_⟩
    rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero _ hn)]
    exact h.symm
  exact ⟨by simpa [hy] using h, hy⟩

/-- At a positive rational gift, a rational zero produces a rational witness of the supplied
polynomial by dividing the witness coordinates by the nonzero homogeneous scale. -/
theorem exists_witness_of_rat_zero {P : MvPolynomial (Option J) ℚ} {M t : ℚ}
    (ht : 0 < t) {d : Point J ℚ} (h : IsZero (RingHom.id ℚ) P M t d) :
    ∃ r : J → ℚ, P.eval₂ (RingHom.id ℚ) (Option.elim · t r) = 0 := by
  obtain ⟨hb, hs, hz⟩ := h
  rw [hb] at hs
  have hw : 0 < d.w := by
    have hs₀ : (d.w - 2 * t) ^ 2 ≤ t ^ 2 := by
      linarith [sq_nonneg (d.v - 2 * t),
        Finset.sum_nonneg (fun j _ ↦ sq_nonneg (d.y j)) (s := Finset.univ),
        Finset.sum_nonneg (fun j _ ↦ sq_nonneg (d.s j)) (s := Finset.univ)]
    have h := (abs_le.mp ((sq_le_sq).mp hs₀)).1
    rw [abs_of_pos ht] at h
    linarith
  let q := d.v ^ 2 - 2 * d.w ^ 2
  have hq : q ≠ 0 := by
    intro h0
    exact hw.ne' (rat_sq_eq_two_mul_sq (sub_eq_zero.mp h0)).2
  have hH : homogeneous (RingHom.id ℚ) P t d.y q = 0 := by
    apply (rat_sq_eq_two_mul_sq (y := M * d.z) ?_).1
    simpa only [mul_pow, ← mul_assoc] using hz
  let r (j : J) := d.y j / q
  have hy : d.y = fun j ↦ q * r j := by
    funext j
    unfold r
    rw [mul_comm, div_mul_cancel₀ _ hq]
  rw [hy, homogeneous_scale] at hH
  exact ⟨r, (mul_eq_zero.mp hH).resolve_left (pow_ne_zero _ hq)⟩

private theorem rat_sum_four_squares {u : ℚ} (hu : 0 ≤ u) :
    ∃ s : Fin 4 → ℚ, ∑ i, s i ^ 2 = u := by
  have hn : 0 ≤ u.num := Rat.num_nonneg.mpr hu
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares (u.num.toNat * u.den)
  have habcd' : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 =
      (u.num.toNat : ℚ) * u.den := by exact_mod_cast habcd
  refine ⟨![a / (u.den : ℚ), b / (u.den : ℚ), c / (u.den : ℚ), d / (u.den : ℚ)], ?_⟩
  have hden : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hnum : (u.num.toNat : ℚ) = u.num := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [hnum] at habcd'
  symm
  nth_rw 1 [← u.num_div_den]
  simp [Fin.sum_univ_succ]
  field_simp
  linear_combination -habcd'

private theorem exists_room (t : ℚ) (ht : 0 < t) (r : J → ℚ) :
    ∃ v : ℚ, 0 < t ^ 2 - (v - 2 * t) ^ 2 -
      ∑ j, ((v ^ 2 - 2 * (2 * t) ^ 2) * r j) ^ 2 := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  let center := 2 * Real.sqrt 2 * (t : ℝ)
  let room (v : ℝ) := (t : ℝ) ^ 2 - (v - 2 * t) ^ 2 -
    ∑ j, ((v ^ 2 - 2 * (2 * t) ^ 2) * (r j : ℝ)) ^ 2
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsmall : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
    refine ⟨?_, ?_⟩
    · exact (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by nlinarith)
    · exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by nlinarith)
  have hwidth : (center - 2 * t) ^ 2 < (t : ℝ) ^ 2 := by
    apply sq_lt_sq'
    · dsimp [center]
      nlinarith [mul_pos ht' (sub_pos.mpr hsmall.1)]
    · dsimp [center]
      nlinarith [mul_pos ht' (sub_pos.mpr hsmall.2)]
  have hscale : center ^ 2 - 2 * (2 * (t : ℝ)) ^ 2 = 0 := by
    dsimp [center]
    linear_combination 4 * (t : ℝ) ^ 2 * hsqrt
  have hpos : 0 < room center := by simpa [room, hscale] using sub_pos.mpr hwidth
  have hc : Continuous room := by unfold room; fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hc).mem_nhds hpos)
  obtain ⟨v, hv₁, hv₂⟩ := exists_rat_btwn (show center - ε < center + ε by linarith)
  have hv : (v : ℝ) ∈ Metric.ball center ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hw : 0 < room v := hball hv
  unfold room at hw
  exact ⟨v, by exact_mod_cast hw⟩

/-- At any positive rational gift, a rational polynomial witness lifts to a rational zero
of the bounded system. -/
theorem exists_rat_zero_of_witness {P : MvPolynomial (Option J) ℚ} {M t : ℚ}
    (ht : 0 < t) {r : J → ℚ} (h : P.eval₂ (RingHom.id ℚ) (Option.elim · t r) = 0) :
    ∃ d, IsZero (RingHom.id ℚ) P M t d := by
  obtain ⟨v, hv⟩ := exists_room t ht r
  let q := v ^ 2 - 2 * (2 * t) ^ 2
  let y (j : J) := q * r j
  let u := t ^ 2 - (v - 2 * t) ^ 2 - ∑ j, y j ^ 2
  obtain ⟨s, hs⟩ := rat_sum_four_squares (show 0 ≤ u from hv.le)
  refine ⟨⟨t, v, 2 * t, y, s, 0⟩, rfl, ?_, ?_⟩
  · change (v - 2 * t) ^ 2 + (2 * t - 2 * t) ^ 2 + (∑ j, y j ^ 2) +
      (∑ i, s i ^ 2) = t ^ 2
    rw [hs]
    unfold u
    ring
  · change homogeneous (RingHom.id ℚ) P t (fun j ↦ q * r j) q ^ 2 = 2 * M ^ 2 * 0 ^ 2
    rw [homogeneous_scale, h]
    simp

/-- The bounded equation preserves rational feasibility of an arbitrary supplied polynomial
at each positive rational gift. The market realization is a separate step. -/
theorem exists_rat_zero_iff {P : MvPolynomial (Option J) ℚ} {M t : ℚ} (ht : 0 < t) :
    (∃ d, equation (RingHom.id ℚ) P M t d = 0) ↔
      ∃ r : J → ℚ, P.eval₂ (RingHom.id ℚ) (Option.elim · t r) = 0 := by
  constructor
  · rintro ⟨d, hd⟩
    exact exists_witness_of_rat_zero ht ((equation_eq_zero_iff _ _ _ _ _).mp hd)
  · rintro ⟨r, hr⟩
    obtain ⟨d, hd⟩ := exists_rat_zero_of_witness (M := M) ht hr
    exact ⟨d, (equation_eq_zero_iff _ _ _ _ _).mpr hd⟩

private theorem sphere_bounds {P : MvPolynomial (Option J) ℚ} {M t : ℝ}
    (ht : 0 ≤ t) {d : Point J ℝ} (h : IsZero (Rat.castHom ℝ) P M t d) :
    t ≤ d.v ∧ d.v ≤ 3 * t ∧ t ≤ d.w ∧ d.w ≤ 3 * t ∧
      (∀ j, |d.y j| ≤ t) ∧ ∀ i, |d.s i| ≤ t := by
  rw [← h.1] at ht ⊢
  have hsum := h.2.1
  have hy : 0 ≤ ∑ j, d.y j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (d.y j)
  have hs : 0 ≤ ∑ i, d.s i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (d.s i)
  have hsq {x : ℝ} (hx : x ^ 2 ≤ d.b ^ 2) : |x| ≤ d.b := by
    simpa [abs_of_nonneg ht] using (sq_le_sq).mp hx
  have hv := abs_le.mp (hsq (x := d.v - 2 * d.b)
    (by linarith [sq_nonneg (d.w - 2 * d.b)]))
  have hw := abs_le.mp (hsq (x := d.w - 2 * d.b)
    (by linarith [sq_nonneg (d.v - 2 * d.b)]))
  refine ⟨by linarith [hv.1], by linarith [hv.2], by linarith [hw.1],
    by linarith [hw.2], ?_, ?_⟩
  · intro j
    have hj : d.y j ^ 2 ≤ ∑ k, d.y k ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (d.y k)) (Finset.mem_univ j)
    exact hsq (by linarith [sq_nonneg (d.v - 2 * d.b), sq_nonneg (d.w - 2 * d.b)])
  · intro i
    have hi : d.s i ^ 2 ≤ ∑ k, d.s k ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (d.s k)) (Finset.mem_univ i)
    exact hsq (by linarith [sq_nonneg (d.v - 2 * d.b), sq_nonneg (d.w - 2 * d.b)])

private noncomputable def homogeneousBound (P : MvPolynomial (Option J) ℚ) : ℝ :=
  ∑ α ∈ P.support, |(P.coeff α : ℝ)| * 27 ^ (witnessDegree P - ∑ j, α (some j))

private theorem homogeneous_le_bound (P : MvPolynomial (Option J) ℚ) {t q : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hq : |q| ≤ 27) {y : J → ℝ} (hy : ∀ j, |y j| ≤ 1) :
    |homogeneous (Rat.castHom ℝ) P t y q| ≤ homogeneousBound P := by
  unfold homogeneous homogeneousBound
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  have hcast (c : ℚ) : (Rat.castHom ℝ) c = (c : ℝ) := rfl
  simp only [abs_mul, abs_pow, abs_of_nonneg ht₀, Finset.abs_prod, hcast]
  have ht : t ^ α none ≤ 1 := pow_le_one₀ ht₀ ht₁
  have hy' : (∏ j, |y j| ^ α (some j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ by positivity) (fun j _ ↦ pow_le_one₀ (abs_nonneg _) (hy j))
  have hq' := pow_le_pow_left₀ (abs_nonneg _) hq
  calc
    _ ≤ |(P.coeff α : ℝ)| * 27 ^ (witnessDegree P - ∑ j, α (some j)) := by
      calc
        _ ≤ |(P.coeff α : ℝ)| * 1 * 1 *
            27 ^ (witnessDegree P - ∑ j, α (some j)) := by
          gcongr
        _ = _ := by ring

/-- One positive integer `M` bounds the branch uniformly for all policies between zero and one.
In particular all primary coordinates fit in the box used by the market construction. -/
theorem exists_uniform_bounds (P : MvPolynomial (Option J) ℚ) :
    ∃ M : ℕ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ d : Point J ℝ,
      IsZero (Rat.castHom ℝ) P M t d →
      0 ≤ d.b ∧ d.b ≤ 1 ∧ 0 ≤ d.v ∧ d.v ≤ 3 ∧ 0 ≤ d.w ∧ d.w ≤ 3 ∧
        (∀ j, |d.y j| ≤ 1) ∧ (∀ i, |d.s i| ≤ 1) ∧ |d.z| < 1 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (homogeneousBound P))
  have hMreal := (le_max_left _ _).trans_lt hM
  have hMpos : 0 < (M : ℝ) := by linarith
  refine ⟨M, by exact_mod_cast hMpos, ?_⟩
  intro t ht₀ ht₁ d h
  obtain ⟨hv₀, hv₁, hw₀, hw₁, hy, hs⟩ := sphere_bounds ht₀ h
  have hv : 0 ≤ d.v := ht₀.trans hv₀
  have hw : 0 ≤ d.w := ht₀.trans hw₀
  have hv' : d.v ≤ 3 := by linarith
  have hw' : d.w ≤ 3 := by linarith
  have hq : |d.v ^ 2 - 2 * d.w ^ 2| ≤ 27 := by
    have hv₂ := (sq_le_sq₀ hv (by norm_num : (0 : ℝ) ≤ 3)).mpr hv'
    have hw₂ := (sq_le_sq₀ hw (by norm_num : (0 : ℝ) ≤ 3)).mpr hw'
    exact abs_le.mpr ⟨by linarith [sq_nonneg d.v], by linarith [sq_nonneg d.w]⟩
  have hy' (j : J) := (hy j).trans ht₁
  refine ⟨h.1 ▸ ht₀, h.1 ▸ ht₁, hv, hv', hw, hw', hy', fun i ↦ (hs i).trans ht₁, ?_⟩
  let H := homogeneous (Rat.castHom ℝ) P t d.y (d.v ^ 2 - 2 * d.w ^ 2)
  have hlt : |H| < M :=
    (homogeneous_le_bound P ht₀ ht₁ hq hy').trans_lt ((le_max_right _ _).trans_lt hM)
  have hsq : H ^ 2 < (M : ℝ) ^ 2 := by
    rw [← sq_abs H]
    exact (sq_lt_sq₀ (abs_nonneg _) hMpos.le).mpr hlt
  have hz := h.2.2
  change H ^ 2 = 2 * (M : ℝ) ^ 2 * d.z ^ 2 at hz
  have hzsq : d.z ^ 2 < 1 := by
    by_contra! hge
    have hmul := mul_le_mul_of_nonneg_left hge (sq_nonneg (M : ℝ))
    nlinarith [sq_pos_of_pos hMpos]
  exact abs_lt_of_sq_lt_sq (by simpa using hzsq) zero_le_one

/-- At zero gift every coordinate of the branch is zero. -/
theorem zero_gift_coordinates {P : MvPolynomial (Option J) ℚ} {M : ℝ} (hM : M ≠ 0)
    {d : Point J ℝ} (h : IsZero (Rat.castHom ℝ) P M 0 d) :
    d.b = 0 ∧ d.v = 0 ∧ d.w = 0 ∧ (∀ j, d.y j = 0) ∧
      (∀ i, d.s i = 0) ∧ d.z = 0 := by
  obtain ⟨hv₀, hv₁, hw₀, hw₁, hy, hs⟩ := sphere_bounds (by norm_num) h
  have hv : d.v = 0 := le_antisymm (by simpa using hv₁) hv₀
  have hw : d.w = 0 := le_antisymm (by simpa using hw₁) hw₀
  have hy₀ (j : J) : d.y j = 0 := abs_eq_zero.mp (le_antisymm (hy j) (abs_nonneg _))
  refine ⟨h.1, hv, hw, hy₀, fun i ↦ abs_eq_zero.mp (le_antisymm (hs i) (abs_nonneg _)), ?_⟩
  have hz := h.2.2
  rw [hv, hw] at hz
  have hq : (0 : ℝ) ^ 2 - 2 * 0 ^ 2 = 0 := by norm_num
  rw [hq] at hz
  have hy' : d.y = fun j ↦ 0 * (fun _ ↦ (0 : ℝ)) j := by
    funext j
    simp [hy₀]
  rw [hy', homogeneous_scale, zero_pow (witnessDegree_pos P).ne'] at hz
  simp [hM] at hz
  exact hz

/-- The coordinates of the bounded system together with the policy input, for use as
variables of a multivariate polynomial. -/
inductive Variable (J : Type*)
  | gift
  | distinguished
  | firstScale
  | secondScale
  | witness (j : J)
  | radius (i : Fin 4)
  | auxiliary

/-- Interpret the variables at a policy and a point. -/
def Variable.assignment (t : R) (d : Point J R) : Variable J → R
  | .gift => t
  | .distinguished => d.b
  | .firstScale => d.v
  | .secondScale => d.w
  | .witness j => d.y j
  | .radius i => d.s i
  | .auxiliary => d.z

variable {S : Type*} [CommRing R] [CommRing S]

private theorem map_homogeneous (f : ℚ →+* R) (g : R →+* S)
    (P : MvPolynomial (Option J) ℚ) (t : R) (y : J → R) (q : R) :
    g (homogeneous f P t y q) = homogeneous (g.comp f) P (g t) (fun j ↦ g (y j)) (g q) := by
  simp [homogeneous, map_sum, map_prod]

/-- The polynomial that encodes the bounded branch, over rational coefficients. -/
noncomputable def boundedPolynomial (P : MvPolynomial (Option J) ℚ) (M : ℚ) :
    MvPolynomial (Variable J) ℚ :=
  equation MvPolynomial.C P (MvPolynomial.C M) (MvPolynomial.X .gift)
    ⟨MvPolynomial.X .distinguished, MvPolynomial.X .firstScale, MvPolynomial.X .secondScale,
      fun j ↦ MvPolynomial.X (.witness j), fun i ↦ MvPolynomial.X (.radius i),
      MvPolynomial.X .auxiliary⟩

/-- Evaluation of the compiled polynomial gives exactly the nonnegative equation. -/
theorem eval_boundedPolynomial (f : ℚ →+* R) (P : MvPolynomial (Option J) ℚ) (M : ℚ)
    (t : R) (d : Point J R) :
    (boundedPolynomial P M).eval₂ f (Variable.assignment t d) = equation f P (f M) t d := by
  let E := MvPolynomial.eval₂Hom f (Variable.assignment t d)
  change E (boundedPolynomial P M) = _
  have hcomp : E.comp MvPolynomial.C = f := by
    ext q
    simp [E]
  have hh : MvPolynomial.eval₂ f (Variable.assignment t d)
      (homogeneous MvPolynomial.C P (MvPolynomial.X .gift)
        (fun j ↦ MvPolynomial.X (.witness j))
        (MvPolynomial.X .firstScale ^ 2 - 2 * MvPolynomial.X .secondScale ^ 2)) =
      homogeneous f P t d.y (d.v ^ 2 - 2 * d.w ^ 2) := by
    change E _ = _
    rw [map_homogeneous MvPolynomial.C E, hcomp]
    simp [E, Variable.assignment]
  simp [boundedPolynomial, equation, E, Variable.assignment, hh]

/-- There is a fixed polynomial of the policy and auxiliary variables with a nonempty,
uniformly bounded real zero set at every real policy in `[0,1]). At every positive rational
policy, its rational zero set is nonempty exactly when the input polynomial has a witness. -/
theorem exists_bounded_polynomial (P : MvPolynomial (Option J) ℚ) :
    ∃ F : MvPolynomial (Variable J) ℚ,
      (∀ (t : ℝ), ∃ d, F.eval₂ (Rat.castHom ℝ) (Variable.assignment t d) = 0) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ d,
        F.eval₂ (Rat.castHom ℝ) (Variable.assignment t d) = 0 →
        d.b = t ∧ 0 ≤ d.v ∧ d.v ≤ 3 ∧ 0 ≤ d.w ∧ d.w ≤ 3 ∧
          (∀ j, |d.y j| ≤ 1) ∧ (∀ i, |d.s i| ≤ 1) ∧ |d.z| < 1) ∧
      (∀ t : ℚ, 0 < t →
        ((∃ d, F.eval₂ (RingHom.id ℚ) (Variable.assignment t d) = 0) ↔
          ∃ r : J → ℚ, P.eval₂ (RingHom.id ℚ) (Option.elim · t r) = 0)) := by
  obtain ⟨M, hM, hbound⟩ := exists_uniform_bounds P
  refine ⟨boundedPolynomial P (M : ℚ), ?_, ?_, ?_⟩
  · intro t
    have hM' : 0 < (Rat.castHom ℝ) (M : ℚ) := by
      simpa using (Nat.cast_pos.mpr hM : 0 < (M : ℝ))
    obtain ⟨d, hd⟩ := exists_real_zero P (t := t) hM'
    exact ⟨d, by rw [eval_boundedPolynomial]; exact (equation_eq_zero_iff _ _ _ _ _).mpr hd⟩
  · intro t ht₀ ht₁ d hd
    rw [eval_boundedPolynomial] at hd
    have hm : (Rat.castHom ℝ) (M : ℚ) = (M : ℝ) := by simp
    rw [hm] at hd
    have hz := (equation_eq_zero_iff _ _ _ _ _).mp hd
    obtain ⟨_, _, hv₀, hv₃, hw₀, hw₃, hy, hs, hz'⟩ := hbound t ht₀ ht₁ d hz
    exact ⟨hz.1, hv₀, hv₃, hw₀, hw₃, hy, hs, hz'⟩
  · intro t ht
    simp_rw [eval_boundedPolynomial, RingHom.id_apply]
    exact exists_rat_zero_iff ht

end ExactSettlement.BoundedEquation
