module

public import TensorCuts.Parity

/-!
# Finite certificates for the rank of an integer lift

A primal pair of rectangular integer matrices bounds the cost from
above. A different rectangular pair exposing a diagonal modulo the
register size gives a matching bound on every lift.
-/

@[expose] public section

namespace TensorCuts.Filtering

open Finset Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Congruent (a : ℤ) (E W : Matrix I I ℤ) : Prop :=
  ∀ i j, E i j ≡ W i j [ZMOD a]

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem transport {a : ℤ} {E W : Matrix I I ℤ} (h : Congruent a E W)
    (P : Matrix J I ℤ) (Q : Matrix I J ℤ) :
    Congruent a (P * E * Q) (P * W * Q) := by
  have he : ∃ N : Matrix I I ℤ, W = E + a • N := by
    choose n hn using fun i j => (h i j).dvd
    refine ⟨Matrix.of n, ?_⟩
    ext i j
    exact sub_eq_iff_eq_add'.mp (hn i j)
  obtain ⟨N,rfl⟩ := he
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul]
  intro i j
  rw [Int.modEq_iff_dvd, Matrix.add_apply, add_sub_cancel_left]
  exact ⟨(P * N * Q) i j, rfl⟩

omit [DecidableEq J] in
theorem cert_upper (L : Matrix I J ℤ) (R : Matrix J I ℤ) :
    ((Int.castRingHom ℝ).mapMatrix (L * R)).rank ≤ Fintype.card J := by
  rw [RingHom.mapMatrix_apply, Matrix.map_mul]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem cert_lower {a : ℤ} {E W : Matrix I I ℤ} (h : Congruent a E W)
    (P : Matrix J I ℤ) (Q : Matrix I J ℤ) (w : J → ℤ)
    (hw : ∀ i, w i ≠ 0) (ha : ∀ i, 2*w i ∣ a)
    (hm : Congruent a (diagonal w) (P * E * Q)) :
    Fintype.card J ≤ ((Int.castRingHom ℝ).mapMatrix W).rank := by
  have hn : (P * W * Q).det ≠ 0 := by
    apply lifted_det 1 _ w a (by simp) hw ha
    intro i j
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact (hm i j).trans (transport h P Q i j)
  let f := Int.castRingHom ℝ
  have h0 : (f.mapMatrix (P * W * Q)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hn
  rw [← rank_of_det_ne_zero h0, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem cert_exact {a : ℤ} {E : Matrix I I ℤ}
    (L : Matrix I J ℤ) (R : Matrix J I ℤ) (he : Congruent a E (L * R))
    (P : Matrix J I ℤ) (Q : Matrix I J ℤ) (w : J → ℤ)
    (hw : ∀ i, w i ≠ 0) (ha : ∀ i, 2*w i ∣ a)
    (hm : Congruent a (diagonal w) (P * E * Q)) :
    ((Int.castRingHom ℝ).mapMatrix (L * R)).rank = Fintype.card J :=
  le_antisymm (cert_upper L R) (cert_lower he P Q w hw ha hm)

end TensorCuts.Filtering

end
