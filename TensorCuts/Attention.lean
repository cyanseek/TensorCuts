module

public import TensorCuts.Sharp
public import TensorCuts.Side
public import Mathlib.Analysis.MeanInequalities

/-!
# A separated softmax head as a random-access test

The scalar output is rounded to the nearest integer. A sufficient logit
gap makes that integer exactly the addressed input. We then ask for its
high word, with the address supplied after the memory write.
-/
@[expose] public section

namespace TensorCuts.Retrieval
open Finset

variable {I K : Type} [Fintype I]

noncomputable def attention (s : I → ℝ) (x : I → ℤ) : ℝ :=
  (∑ j, Real.exp (s j) * x j) / ∑ j, Real.exp (s j)

/-- A bound using unnormalized positive weights. -/
theorem attention_error {i : I} {s : I → ℝ} {x : I → ℤ} {V R : ℝ}
    (nonneg : ∀ j, 0 ≤ x j) (cap : ∀ j, (x j : ℝ) ≤ V)
    (pos : 0 < R) (gap : ∀ j, j ≠ i → Real.log R + s j ≤ s i)
    (room : 2 * (↑(Fintype.card I - 1) : ℝ) * V < R) :
    |attention s x - x i| < 1/2 := by
  classical
  let w (j : I) := Real.exp (s j)
  let z := ∑ j, w j
  have wpos (j : I) : 0 < w j := Real.exp_pos _
  have hz : w i ≤ z := single_le_sum (fun j _ => (wpos j).le) (mem_univ i)
  have zpos := (wpos i).trans_le hz
  have nn (j : I) : 0 ≤ (x j : ℝ) := by exact_mod_cast nonneg j
  have hd (j : I) : |(x j : ℝ) - x i| ≤ V := by
    rw [abs_le]
    constructor <;> linarith only [nn i, nn j, cap i, cap j]
  have bound (j : I) (hj : j ∈ univ.erase i) :
      |w j * ((x j : ℝ) - x i)| ≤ w i / R * V := by
    have ge := Real.exp_le_exp.mpr (gap j (mem_erase.mp hj).1)
    rw [Real.exp_add, Real.exp_log pos, mul_comm R] at ge
    rw [abs_mul, abs_of_pos (wpos _)]
    exact mul_le_mul ((le_div_iff₀ pos).mpr ge) (hd j) (abs_nonneg _)
      (div_nonneg (wpos _).le pos.le)
  have diff : attention s x - x i = (∑ j ∈ univ.erase i,
      w j * ((x j : ℝ) - x i)) / z := by
    rw [sum_erase_eq_sub (mem_univ i)]
    simp only [sub_self, mul_zero, sub_zero, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [sub_div, mul_div_cancel_left₀ _ zpos.ne']
    rfl

  rw [diff, abs_div, abs_of_pos zpos, div_lt_iff₀ zpos]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  refine lt_of_le_of_lt (sum_le_sum bound) ?_
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ]
  have hl : (↑(Fintype.card I - 1) : ℝ)*(w i/R*V) < 1/2*w i := by
    apply lt_of_mul_lt_mul_right _ pos.le
    calc
      _ = ((↑(Fintype.card I - 1) : ℝ)*V)*(w i/R * R) := by ring
      _ = ((↑(Fintype.card I - 1) : ℝ)*V)*w i := by rw [div_mul_cancel₀ _ pos.ne']
      _ < _ := by linarith only [mul_lt_mul_of_pos_right room (wpos i)]
  exact hl.trans_le (mul_le_mul_of_nonneg_left hz (by norm_num))

/-- A separated logit row exactly retrieves an integer after rounding. -/
theorem rounded_attention {i : I} {s : I → ℝ} {x : I → ℤ} {V R : ℝ}
    (nonneg : ∀ j, 0 ≤ x j) (cap : ∀ j, (x j : ℝ) ≤ V)
    (pos : 0 < R) (gap : ∀ j, j ≠ i → Real.log R + s j ≤ s i)
    (room : 2 * (↑(Fintype.card I - 1) : ℝ) * V < R) :
    ⌊attention s x + 1/2⌋ = x i := by
  obtain ⟨hl, hr⟩ := abs_lt.mp (attention_error nonneg cap pos gap room)
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

variable {t : ℕ}

/-- Query one softmax row, round, then extract its high word using stride L. -/
noncomputable def query (t : ℕ) (L : ℤ) (s : I → I → ℝ) (x : I → ℤ) (i : I) : Word t :=
  ((⌊attention (s i) x + 1/2⌋ / L : ℤ) : Word t)

theorem query_exact {a : I → ℤ} {L : ℤ} {s : I → I → ℝ} {R : ℝ}
    (positive : 0 < L) (lo : ∀ j, 0 ≤ a j) (hi : ∀ j, a j < L)
    (pos : 0 < R) (gap : ∀ i j, j ≠ i → Real.log R + s i j ≤ s i i)
    (room : 2 * (↑(Fintype.card I - 1) : ℝ) *
      ((L * (↑(2^(t+1) : ℕ) : ℤ) - 1 : ℤ) : ℝ) < R)
    (x : I → Word t) (i : I) :
    query t L s (value a L x) i = x i := by
  have nn (j : I) : 0 ≤ value a L x j :=
    add_nonneg (lo j) (mul_nonneg positive.le (Int.natCast_nonneg _))
  have cap (j : I) : (value a L x j : ℝ) ≤ ((L * (↑(2^(t+1) : ℕ) : ℤ) - 1 : ℤ) : ℝ) := by
    have bound : ((x j).val : ℤ) + 1 ≤ (↑(2^(t+1) : ℕ) : ℤ) := by
      exact_mod_cast (ZMod.val_lt (x j))
    rw [Int.cast_le]
    unfold value
    linarith only [hi j, mul_le_mul_of_nonneg_left bound positive.le]
  unfold query
  rw [rounded_attention nn cap pos (gap i) room]
  unfold value
  rw [Int.add_mul_ediv_left _ _ positive.ne', Int.ediv_eq_zero_of_lt (lo i) (hi i),
      zero_add, Int.cast_natCast, ZMod.natCast_zmod_val]


variable [DecidableEq I] [Fintype K]

/-- End-to-end success bound against the actual rounded attention target.
The cache can use different polynomials in all input coordinates.
The decoder receives all registers and the requested address. -/
theorem attention_hits (expr : K → Expr I) {a : I → ℤ} {L : ℤ} {s : I → I → ℝ} {R : ℝ}
    (positive : 0 < L) (lo : ∀ j, 0 ≤ a j) (hi : ∀ j, a j < L)
    (pos : 0 < R) (gap : ∀ i j, j ≠ i → Real.log R + s i j ≤ s i i)
    (room : 2 * (↑(Fintype.card I - 1) : ℝ) *
      ((L * (↑(2^(t+1) : ℕ) : ℤ) - 1 : ℤ) : ℝ) < R)
    (stride : (L : Word t) = 0) (read : (K → ℤ) → I → Word t) :
    Fintype.card (Word t) *
      (∑ i, ∑ x : I → Word t, if query t L s (value a L x) i =
        read (cache expr a L x) i then 1 else 0) ≤
      Fintype.card (I → Word t) *
        (Fintype.card I + Fintype.card K * (Fintype.card (Word t) - 1)) := by
  simp_rw [query_exact positive lo hi pos gap room]
  exact polynomial_hits expr a stride read


/-- Dot-product scores of distinct signed binary address codes. The
query scale after the usual square-root normalization is 8 log 2. -/
noncomputable def binaryLogits {D : Type} [Fintype D] (key : I → D → Bool)
    (i j : I) : ℝ :=
  8 * Real.log 2 * (Fintype.card D - 2 *
    ((univ.filter fun h => key i h ≠ key j h).card : ℝ))

omit [DecidableEq I] [Fintype I] in
theorem binary_gap {D : Type} [Fintype D] {key : I → D → Bool}
    (inj : Function.Injective key) (i j : I) (ne : j ≠ i) :
    Real.log 65536 + binaryLogits key i j ≤ binaryLogits key i i := by
  have diff : (univ.filter fun h => key i h ≠ key j h).Nonempty := by
    by_contra none
    apply ne
    apply inj
    funext h
    by_contra he
    exact none ⟨h, mem_filter.mpr ⟨mem_univ h, Ne.symm he⟩⟩
  have hd : (1 : ℝ) ≤ ((univ.filter fun h => key i h ≠ key j h).card : ℝ) := by
    exact_mod_cast (card_pos.mpr diff)
  have hl : Real.log 65536 = 16 * Real.log 2 := by
    rw [show (65536 : ℝ) = (2:ℝ)^16 by norm_num, Real.log_pow]
    norm_num
  have hp := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  simp only [binaryLogits, ne_eq, not_true_eq_false, filter_false, card_empty, Nat.cast_zero]
  linarith only [hl, mul_le_mul_of_nonneg_left hd hp]

/-- A four-byte polynomial memory has accuracy at most 17/32 on the
high nibbles of eight bytes, for every fixed vector of low nibbles. -/
theorem eight_bytes {D : Type} [Fintype D] {key : Fin 8 → D → Bool}
    (inj : Function.Injective key) (expr : Fin 4 → Expr (Fin 8))
    {a : Fin 8 → ℤ} (lo : ∀ j, 0 ≤ a j) (hi : ∀ j, a j < 16)
    (read : (Fin 4 → ℤ) → Fin 8 → Word 3) :
    32 * (∑ i, ∑ x : Fin 8 → Word 3,
      if query 3 16 (binaryLogits key) (value a 16 x) i =
        read (cache expr a 16 x) i then 1 else 0) ≤ 17 * (8 * 16^8) := by
  have hw : ((16 : ℤ) : Word 3) = 0 := by decide
  have bd := attention_hits (t := 3) expr (by decide : (0 : ℤ) < 16) lo hi
    (by norm_num : (0 : ℝ) < 65536) (binary_gap inj)
    (by norm_num [Fintype.card_fin]) hw read
  have qcard : Fintype.card (Word 3) = 16 := ZMod.card _
  have xcard : Fintype.card (Fin 8 → Word 3) = 16^8 := by
    rw [Fintype.card_fun, qcard, Fintype.card_fin]
  rw [xcard, qcard, Fintype.card_fin, Fintype.card_fin] at bd
  omega

end TensorCuts.Retrieval

end
