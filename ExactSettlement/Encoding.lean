/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactSettlement.BoundedEquation
public import ExactSettlement.Policy
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic

/-! # Primary coordinates of the bounded polynomial branch -/

@[expose] public section

open Set ExactSettlement.BoundedEquation

namespace ExactSettlement.Encoding

variable {J : Type} [Fintype J]

inductive Coord (J : Type)
  | b | v | w | y (j : J) | radius (i : Fin 4) | z
  deriving Fintype

def decode {R : Type*} [Ring R] (x : Coord J → R) : Point J R :=
  ⟨x .b - 5, x .v - 5, x .w - 5, fun j ↦ x (.y j) - 5,
    fun i ↦ x (.radius i) - 5, x .z - 5⟩

def encode {R : Type*} [Ring R] (d : Point J R) : Coord J → R
  | .b => d.b + 5
  | .v => d.v + 5
  | .w => d.w + 5
  | .y j => d.y j + 5
  | .radius i => d.s i + 5
  | .z => d.z + 5

omit [Fintype J] in
@[simp] theorem decode_encode {R : Type*} [Ring R] (d : Point J R) : decode (encode d) = d := by
  cases d
  simp [decode, encode]

omit [Fintype J] in
@[simp] theorem encode_decode {R : Type*} [Ring R] (x : Coord J → R) : encode (decode x) = x := by
  funext j
  cases j <;> simp [encode, decode]

noncomputable def lifted (P : MvPolynomial (Option J) ℚ) (M : ℚ) :
    MvPolynomial (Option (Coord J)) ℚ :=
  (boundedPolynomial P M).eval₂ MvPolynomial.C (BoundedEquation.Variable.assignment
    (MvPolynomial.X none) (decode (fun j ↦ MvPolynomial.X (some j))))

theorem eval_lifted {R : Type*} [CommRing R] (f : ℚ →+* R)
    (P : MvPolynomial (Option J) ℚ) (M : ℚ) (t : R) (x : Coord J → R) :
    (lifted P M).eval₂ f (Policy.inputs t x) = equation f P (f M) t (decode x) := by
  unfold lifted
  have hf : (MvPolynomial.eval₂Hom f (Policy.inputs t x)).comp MvPolynomial.C = f := by
    ext q
    simp
  change MvPolynomial.eval₂Hom f (Policy.inputs t x) (MvPolynomial.eval₂ _ _ _) = _
  rw [MvPolynomial.hom_eval₂, hf]
  have h : (fun i ↦ MvPolynomial.eval₂Hom f (Policy.inputs t x)
      (BoundedEquation.Variable.assignment (MvPolynomial.X none)
        (decode (fun j ↦ MvPolynomial.X (some j))) i)) =
      BoundedEquation.Variable.assignment t (decode x) := by
    funext j
    cases j <;> simp [BoundedEquation.Variable.assignment, Policy.inputs, decode]
  rw [h, eval_boundedPolynomial]

noncomputable def field (P : MvPolynomial (Option J) ℚ) (M : ℚ) (i : Coord J) :
    MvPolynomial (Option (Coord J)) ℚ :=
  (MvPolynomial.C 5 - MvPolynomial.X (some i)) * lifted P M

noncomputable def realEquation (P : MvPolynomial (Option J) ℚ) (M : ℚ)
    (t : ℝ) (x : Coord J → ℝ) : ℝ :=
  equation (Rat.castHom ℝ) P (M : ℝ) t (decode x)

theorem eval_field (P : MvPolynomial (Option J) ℚ) (M : ℚ)
    (t : ℝ) (x : Coord J → ℝ) (i : Coord J) :
    (field P M i).eval₂ (Rat.castHom ℝ) (Policy.inputs t x) =
      (5 - x i) * realEquation P M t x := by
  rw [field, MvPolynomial.eval₂_mul, eval_lifted]
  simp [realEquation, Policy.inputs]

/-- One normalization works at every gift in the policy interval. -/
theorem exists_realEquation (P : MvPolynomial (Option J) ℚ) :
    ∃ M : ℚ, 0 < M ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, realEquation P M t x = 0 →
        ∀ i, x i ∈ Icc 2 8) ∧
      (∀ t x, realEquation P M t x = 0 → x .b = 5 + t) ∧
      (∀ x, realEquation P M 0 x = 0 → x = fun _ ↦ 5) ∧
      (∀ t : ℝ, ∃ x, realEquation P M t x = 0) ∧
      (∀ t : ℚ, 0 < t → ((∃ x : Coord J → ℚ, realEquation P M t (fun i ↦ (x i : ℝ)) = 0) ↔
        ∃ r : J → ℚ, P.eval₂ (RingHom.id ℚ) (Policy.inputs t r) = 0)) := by
  obtain ⟨M, hM, hB⟩ := exists_uniform_bounds P
  have hm : ((M : ℚ) : ℝ) = (M : ℝ) := by norm_cast
  refine ⟨M, by exact_mod_cast hM, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx i
    unfold realEquation at hx
    rw [hm] at hx
    have hz := (equation_eq_zero_iff _ _ _ _ _).mp hx
    obtain ⟨hb₀,hb₁,hv₀,hv₁,hw₀,hw₁,hy,hs,hz'⟩ := hB t ht.1 ht.2 _ hz
    cases i with
    | b => exact ⟨by linarith [show 0 ≤ x .b - 5 from hb₀],
        by linarith [show x .b - 5 ≤ 1 from hb₁]⟩
    | v => exact ⟨by linarith [show 0 ≤ x .v - 5 from hv₀],
        by linarith [show x .v - 5 ≤ 3 from hv₁]⟩
    | w => exact ⟨by linarith [show 0 ≤ x .w - 5 from hw₀],
        by linarith [show x .w - 5 ≤ 3 from hw₁]⟩
    | y j =>
      have H := abs_le.mp (hy j)
      change -(1 : ℝ) ≤ x (.y j) - 5 ∧ x (.y j) - 5 ≤ 1 at H
      exact ⟨by linarith [H.1], by linarith [H.2]⟩
    | radius j =>
      have H := abs_le.mp (hs j)
      change -(1 : ℝ) ≤ x (.radius j) - 5 ∧ x (.radius j) - 5 ≤ 1 at H
      exact ⟨by linarith [H.1], by linarith [H.2]⟩
    | z =>
      have H := abs_lt.mp hz'
      change -(1 : ℝ) < x .z - 5 ∧ x .z - 5 < 1 at H
      exact ⟨by linarith [H.1], by linarith [H.2]⟩
  · intro t x hx
    have he := ((equation_eq_zero_iff _ _ _ _ _).mp hx).1
    change x .b - 5 = t at he
    linarith
  · intro x hx
    unfold realEquation at hx
    rw [hm] at hx
    have hz := (equation_eq_zero_iff _ _ _ _ _).mp hx
    obtain ⟨hb,hv,hw,hy,hs,hz'⟩ := zero_gift_coordinates (by exact_mod_cast hM.ne') hz
    funext j
    cases j with
    | b => exact sub_eq_zero.mp hb
    | v => exact sub_eq_zero.mp hv
    | w => exact sub_eq_zero.mp hw
    | y j => exact sub_eq_zero.mp (hy j)
    | radius i => exact sub_eq_zero.mp (hs i)
    | z => exact sub_eq_zero.mp hz'
  · intro t
    have hM' : 0 < ((M : ℚ) : ℝ) := by exact_mod_cast hM
    obtain ⟨d, hd⟩ := exists_real_zero P (t := t) hM'
    exact ⟨encode d, by simpa only [realEquation, decode_encode] using
      (equation_eq_zero_iff _ _ _ _ _).mpr hd⟩
  · intro t ht
    have hm (x : Coord J → ℚ) :
        ((lifted P (M : ℚ)).eval₂ (RingHom.id ℚ) (Policy.inputs t x) : ℚ) =
          equation (RingHom.id ℚ) P M t (decode x) := eval_lifted _ _ _ _ _
    have hr (x : Coord J → ℚ) :
        (((lifted P (M : ℚ)).eval₂ (RingHom.id ℚ) (Policy.inputs t x) : ℚ) : ℝ) =
          realEquation P M t (fun i ↦ (x i : ℝ)) := by
      change (Rat.castHom ℝ) (MvPolynomial.eval₂ _ _ _) = _
      rw [MvPolynomial.hom_eval₂]
      change (lifted P (M : ℚ)).eval₂ (Rat.castHom ℝ) _ = _
      have he : (fun i ↦ (Rat.castHom ℝ) (Policy.inputs t x i)) =
          Policy.inputs (t : ℝ) (fun i ↦ (x i : ℝ)) := by
        funext i; cases i <;> rfl
      rw [he, eval_lifted]
      rfl
    have he : (∃ x : Coord J → ℚ, realEquation P M t (fun i ↦ (x i : ℝ)) = 0) ↔
        ∃ d, equation (RingHom.id ℚ) P (M : ℚ) t d = 0 := by
      constructor
      · rintro ⟨x, hx⟩
        rw [← hr, hm] at hx
        exact ⟨decode x, by exact_mod_cast hx⟩
      · rintro ⟨d, hd⟩
        refine ⟨encode d, ?_⟩
        rw [← hr, hm, decode_encode, hd, Rat.cast_zero]
    rw [he, exists_rat_zero_iff ht]
    rfl

end ExactSettlement.Encoding
