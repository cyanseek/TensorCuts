module

public import TensorCuts.TwoErrors

/-!
# Bounding the gain over the zero output

A tangent bound on row volumes retains the exact cost of the missing
directions. It gives a linear bound on the total squared-error improvement,
even for a one-bit register and arbitrarily small positive improvement.
-/

@[expose] public section

namespace TensorCuts.MatrixBound

open Finset Matrix Real

variable {s : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem tangent_volume (A : Matrix (Fin s) (Fin s) ℝ) (hn : A.det ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    2 * t^2 * (log |A.det| - s * log t) ≤ mass A - s * t^2 := by
  let x (i : Fin s) := ∑ j, (A i j)^2
  have hp : 0 < t^2 := by positivity
  have he (i : Fin s) : x i ≤ t^2 * exp (x i/t^2 - 1) := by
    rw [← div_le_iff₀' hp]
    linarith only [add_one_le_exp (x i/t^2 - 1)]
  have hb : |A.det|^2 ≤ ∏ i, t^2 * exp (x i/t^2 - 1) :=
    (hadamard A).trans (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (fun i _ => he i))
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum,
    sum_sub_distrib, ← Finset.sum_div, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    mul_one] at hb
  have hl := Real.log_le_log (pow_pos (abs_pos.mpr hn) _) hb
  rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_exp] at hl
  norm_num only [Nat.cast_ofNat] at hl
  change 2 * log |A.det| ≤ s * (2 * log t) + (mass A / t^2 - s) at hl
  have hk := mul_le_mul_of_nonneg_right hl hp.le
  rw [add_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hk
  nlinarith only [hk]

omit [DecidableEq I] in
/-- The grid and the wraps give a lower bound on every full minor. -/
theorem log_floor {S M : ℤ} (hs : 0 < S) (hm : 1 < M)
    {X U : Matrix I I ℝ} (h : Register S M X U)
    {r c : Fin s → I} (hn : (U.submatrix r c).det ≠ 0) :
    s * log M - X.rank * (log S + log M) ≤ log |(U.submatrix r c).det| := by
  have hs' : (1 : ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
  have hm' : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  have hp : (0 : ℝ) < S := by linarith
  have hq : (0 : ℝ) < M := by linarith
  have hv := readout_volume hs (h.restrict r c) hn
  rw [Int.cast_mul, Fintype.card_fin] at hv
  have hl := Real.log_le_log (by positivity) hv
  rw [Real.log_pow, Real.log_mul hp.ne' hq.ne',
    Real.log_mul (by positivity) (abs_ne_zero.mpr hn), Real.log_pow] at hl
  have hsub : (s : ℝ) - X.rank ≤ ↑(s - (X.submatrix r c).rank) := by
    have hh : s ≤ s - (X.submatrix r c).rank + X.rank := by
      have := rank_submatrix_le X r c
      omega
    rw [sub_le_iff_le_add]
    exact_mod_cast hh
  have hsum : 0 ≤ log S + log M :=
    add_nonneg (Real.log_nonneg hs') (Real.log_nonneg (by linarith))
  nlinarith only [hl, mul_le_mul_of_nonneg_right hsub hsum]


noncomputable def gain (U : Matrix I I ℝ) :=
  (Fintype.card I : ℝ) - mass (1 - U)

theorem gain_le_rank (U : Matrix I I ℝ) : gain U ≤ U.rank := by
  unfold gain
  linarith only [rank_penalty U]

/-- A family of supporting inequalities. No relative error hypothesis. -/
theorem support {S M : ℤ} (hs : 0 < S) (hm : 1 < M)
    {X U : Matrix I I ℝ} (h : Register S M X U)
    {a : ℝ} (ha : 0 ≤ a) :
    gain U + (2*a*(1+a)*(log M - log (1+a)) - (1-a^2)) * U.rank ≤
      2*a*(1+a)*X.rank*(log S + log M) := by
  obtain ⟨r,c,hr,hc,hn⟩ := full_minor U rfl
  have ht : 0 < 1+a := by positivity
  have lo := log_floor hs hm h hn
  have hi := tangent_volume _ hn ht
  have hmass := mass_submatrix U hr hc
  obtain ⟨P, hp, he⟩ := residual U
  have hbudget : a * mass U ≤ (1+a) * ((1+a) * U.rank - gain U) := by
    have hh := mass_add U P a
    rw [hp] at hh
    unfold gain
    rw [he]
    nlinarith only [hh]
  have hvol :
      2 * (1+a)^2 * (U.rank * (log M - log (1+a)) - X.rank * (log S + log M)) ≤
        mass U - U.rank * (1+a)^2 := by
    nlinarith only [hi, hmass,
      mul_le_mul_of_nonneg_left lo (sq_nonneg (1 + a))]
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [hbudget, mul_le_mul_of_nonneg_left hvol ha]

/-- The choice a=1 gives a positive coefficient down to modulus two.
The inequality is linear in the gain and holds at any loss. -/
theorem linear_gain {S M : ℤ} (hs : 0 < S) (hm : 1 < M)
    {X U : Matrix I I ℝ} (h : Register S M X U) :
    (1 + 4*(log M - log 2)) * gain U ≤ 4 * X.rank * (log S + log M) := by
  have hl := support hs hm h (show (0 : ℝ) ≤ 1 from zero_le_one)
  rw [show (1 : ℝ) + 1 = 2 from by norm_num] at hl
  have hm' : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  have he := Real.log_le_log (by norm_num) hm'
  nlinarith only [hl, mul_le_mul_of_nonneg_left (gain_le_rank U) (sub_nonneg.mpr he)]


noncomputable def charge (q : ℕ) : ℝ := 1 + 4 * (q - (1 : ℝ)) * log 2

noncomputable def budget (b q : ℕ) : ℝ := 4 * (b + (q : ℝ)) * log 2

theorem charge_pos {q : ℕ} (hq : 1 ≤ q) : 0 < charge q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold charge
  have := sub_nonneg.mpr hq'
  have : 0 < log 2 := Real.log_pos (by norm_num)
  positivity

theorem budget_nn (b q : ℕ) : 0 ≤ budget b q := by
  unfold budget
  have : 0 < log 2 := Real.log_pos (by norm_num)
  positivity

theorem bit_gain {b q : ℕ} (hq : 1 ≤ q)
    {X U : Matrix I I ℝ} (h : Register (2^b) (2^q) X U) :
    charge q * gain U ≤ budget b q * X.rank := by
  have hm : (1 : ℤ) < 2^q := one_lt_pow₀ (by norm_num) (by omega)
  have hh := linear_gain (by positivity) hm h
  push_cast at hh
  rw [Real.log_pow, Real.log_pow] at hh
  unfold charge budget
  nlinarith only [hh]

/-- A rational form convenient for counting and limits. -/
theorem three_bits {b q : ℕ} (hq : 1 ≤ q)
    {X U : Matrix I I ℝ} (h : Register (2^b) (2^q) X U) :
    gain U ≤ 3 * (1 + (b : ℝ)/q) * X.rank := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℝ) := by linarith
  have hl : 1/2 ≤ log 2 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hh
    linarith
  have hu : log 2 ≤ 3/4 := by
    have h1 := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (23/20)^5 by norm_num)
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 23/20 by norm_num)
    norm_num at h1
    linarith
  have hc : (q : ℝ) ≤ charge q := by
    unfold charge
    nlinarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hq'), hq']
  apply le_of_mul_le_mul_left _ (charge_pos hq)
  refine (bit_gain hq h).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  apply le_of_mul_le_mul_right _ hp
  unfold budget
  rw [mul_assoc (charge q), mul_assoc 3, add_mul, div_mul_cancel₀ _ hp.ne', one_mul]
  have h0 : 0 ≤ (q : ℝ) + b := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num)
    h0), mul_le_mul_of_nonneg_right hc h0]

end TensorCuts.MatrixBound

end
