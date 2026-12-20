module

public import TensorCuts.Divisible
public import TensorCuts.Volume
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A rank bound with both ordinary and modular errors

Formalization of the determinant comparison in Section 4.3 of
P. Feng, Arithmetic Tensor Geometry and the Cost of Sharing Information.
The main statement uses a general integer scale and modulus.
-/

@[expose] public section

namespace TensorCuts.MatrixBound

open Finset Matrix Real

variable {I : Type} [Fintype I] [DecidableEq I]

theorem comparison {S M : ℤ} (hs : 0 < S) (hm : 1 < M)
    {X U : Matrix I I ℝ} (h : Register S M X U)
    {a : ℝ} (ha : 0 ≤ a) (hlt : a ≤ 1)
    (hb : mass (1 - U) ≤ a^2 * Fintype.card I) :
    ((S : ℝ) * M) ^ (U.rank - X.rank) ≤ ((S : ℝ) * (1+a)) ^ U.rank := by
  obtain ⟨r,c,hr,hc,hn⟩ := full_minor U rfl
  have h1 := minor_volume U ha hlt hb rfl hr hc
  have h2 := readout_volume hs (h.restrict r c) hn
  rw [Int.cast_mul, Fintype.card_fin] at h2
  have hp : (1 : ℝ) ≤ (S : ℝ) * M := by
    exact_mod_cast (show (1 : ℤ) ≤ S * M from one_le_mul_of_one_le_of_one_le (by omega) (by omega))
  calc
    _ ≤ ((S : ℝ)*M) ^ (U.rank - (X.submatrix r c).rank) :=
      pow_le_pow_right₀ hp (Nat.sub_le_sub_left (rank_submatrix_le X r c) _)
    _ ≤ _ := h2
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem rank_bound {S M : ℤ} (hs : 0 < S) (hm : 1 < M)
    {X U : Matrix I I ℝ} (h : Register S M X U)
    {a : ℝ} (ha : 0 ≤ a) (hlt : a ≤ 1)
    (hb : mass (1 - U) ≤ a^2 * Fintype.card I) :
    (1 - a^2) * Fintype.card I * (log M - log (1+a)) ≤
      (X.rank : ℝ) * (log S + log M) := by
  have hs' : (1 : ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
  have hm' : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  have hp : (0 : ℝ) < S := by linarith
  have hq : (0 : ℝ) < M := by linarith
  have hr : 0 < 1+a := by linarith
  have hl := Real.log_le_log (by positivity) (comparison hs hm h ha hlt hb)
  rw [Real.log_pow, Real.log_pow, Real.log_mul hp.ne' hq.ne', Real.log_mul hp.ne' hr.ne'] at hl
  have hu : (1 - a^2) * Fintype.card I ≤ (U.rank : ℝ) := by
    nlinarith only [rank_penalty U, hb]
  have hsub : (U.rank : ℝ) - X.rank ≤ ↑(U.rank - X.rank) := by
    by_cases hc : X.rank ≤ U.rank
    · rw [Nat.cast_sub hc]
    · have hh : (U.rank : ℝ) < X.rank := by exact_mod_cast Nat.lt_of_not_ge hc
      exact (sub_nonpos.mpr hh.le).trans (by positivity)
  have hsum : 0 ≤ log S + log M :=
    add_nonneg (Real.log_nonneg hs') (Real.log_nonneg (by linarith))
  have hz : 0 ≤ log M - log (1+a) :=
    sub_nonneg.mpr (Real.log_le_log hr (by linarith))
  refine le_trans (mul_le_mul_of_nonneg_right hu hz) ?_
  nlinarith only [hl, mul_le_mul_of_nonneg_right hsub hsum]

/-- Dyadic grid with b fractional and q integer bits. The relative
Frobenius error is bounded by a and lies in the interval [0,1]. -/
theorem bit_bound {b q : ℕ} (hq : 1 ≤ q)
    {X U : Matrix I I ℝ} (h : Register (2^b) (2^q) X U)
    {a : ℝ} (ha : 0 ≤ a) (hlt : a ≤ 1)
    (hb : mass (1 - U) ≤ a^2 * Fintype.card I) :
    (1 - a^2) * Fintype.card I * (q - log (1+a) / log 2) ≤
      (X.rank : ℝ) * (b + (q : ℝ)) := by
  have hm : (1 : ℤ) < 2^q := one_lt_pow₀ (by norm_num) (by omega)
  have he := rank_bound (by positivity) hm h ha hlt hb
  push_cast at he
  rw [Real.log_pow, Real.log_pow] at he
  have hp : 0 < log 2 := Real.log_pos (by norm_num)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc, sub_mul (q : ℝ) _ (log 2), div_mul_cancel₀ _ hp.ne']
  nlinarith only [he]

/-- An error-dependent positive fraction of the original size is
required after weighting width by the register precision ratio. -/
theorem normalized {b q : ℕ} (hq : 1 ≤ q)
    {X U : Matrix I I ℝ} (h : Register (2^b) (2^q) X U)
    {a : ℝ} (ha : 0 ≤ a) (hlt : a ≤ 1)
    (hb : mass (1 - U) ≤ a^2 * Fintype.card I) :
    (1 - a^2) * (1 - log (1+a) / log 2) * Fintype.card I ≤
      (X.rank : ℝ) * (1 + (b : ℝ)/q) := by
  have he := bit_bound hq h ha hlt hb
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < q := by linarith
  have h1 : 0 ≤ log (1+a) / log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  have h2 : 0 ≤ (1 - a^2) * Fintype.card I := mul_nonneg (by nlinarith) (by positivity)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc (X.rank : ℝ), add_mul, div_mul_cancel₀ _ hp.ne', one_mul]
  have hx : (1 - log (1+a) / log 2) * q ≤ q - log (1+a) / log 2 := by
    nlinarith
  nlinarith only [he, mul_le_mul_of_nonneg_left hx h2]

theorem fraction_pos {a : ℝ} (ha : 0 ≤ a) (hlt : a < 1) :
    0 < (1 - a^2) * (1 - log (1+a) / log 2) := by
  apply mul_pos (by nlinarith)
  refine sub_pos.mpr ((div_lt_one (Real.log_pos (by norm_num))).mpr ?_)
  exact Real.log_lt_log (by linarith) (by linarith)

end TensorCuts.MatrixBound

end
