module

public import TensorCuts.BankVolume

/-!
# Replace one long product by a short sum on a coarse common grid

Only one operand is expanded. Each digit multiplies a rounded multiple
of the other operand. The global approximation is measured before wrap.
-/

@[expose] public section

namespace TensorCuts.BankBits

open Finset

variable {H n z : ℕ}

def window (H z i : ℕ) := z / H^i % H

theorem restore (hH : 0 < H) (hz : z < H^n) :
    ∑ i ∈ range n, window H z i * H^i = z := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero] at hz
    simp [show z = 0 by omega]
  | succ n ih =>
    have ht := ih ((Nat.div_lt_iff_lt_mul hH).mpr (show z < H^n*H from by
      rwa [← pow_succ]))
    rw [sum_range_succ']
    simp only [window,pow_succ',← Nat.div_div_eq_div_mul,pow_zero,Nat.div_one,mul_one]
    unfold window at ht
    simp only [mul_left_comm (_:ℕ) H]
    rw [← mul_sum,ht,add_comm]
    exact Nat.mod_add_div _ _

noncomputable def digit (H : ℕ) (a : ℝ) (i : ℕ) : ℤ :=
  let u := window H ⌊(H:ℝ)*|a|⌋₊ i
  if 0 ≤ a then (u:ℤ) else -(u:ℤ)

theorem small_digit (hH : 0 < H) (a : ℝ) (i : ℕ) : |(digit H a i:ℝ)| ≤ H := by
  have hw : (window H ⌊(H:ℝ)*|a|⌋₊ i:ℝ) ≤ H := by
    exact_mod_cast (Nat.mod_lt (⌊(H:ℝ)*|a|⌋₊ / H^i) hH).le
  unfold digit
  split <;> simpa using hw

theorem digits (hH : 0 < H) {a : ℝ} (ha : (H:ℝ)*|a| < (H:ℝ)^n) :
    |(H:ℝ)*a - ∑ i ∈ range n, (digit H a i:ℝ) * (H:ℝ)^i| ≤ 1 := by
  have h0 : 0 ≤ (H:ℝ)*|a| := by positivity
  have hz : ⌊(H:ℝ)*|a|⌋₊ < H^n := (Nat.floor_lt h0).mpr (by simpa)
  have he : (∑ i ∈ range n, (window H ⌊(H:ℝ)*|a|⌋₊ i:ℝ)*(H:ℝ)^i) =
      (⌊(H:ℝ)*|a|⌋₊:ℝ) := by exact_mod_cast restore hH hz
  have hf := Nat.floor_le h0
  have ht := Nat.lt_floor_add_one ((H:ℝ)*|a|)
  by_cases hp : 0 ≤ a
  · simp only [digit,ite_eq_left hp,Int.cast_natCast,he]
    rw [abs_of_nonneg hp] at *
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  · simp only [digit,ite_eq_right hp,Int.cast_neg,Int.cast_natCast,neg_mul,sum_neg_distrib,he]
    rw [abs_of_neg (not_le.mp hp)] at *
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

noncomputable def mate (H : ℕ) (b : ℝ) (i : ℕ) : ℤ :=
  ⌊(H:ℝ)^i * ((H:ℝ)*b)⌋

theorem window_error (hH : 0 < H) (a b : ℝ) (i : ℕ) :
    |(digit H a i:ℝ)*(H:ℝ)^i*((H:ℝ)*b) -
      ((digit H a i * mate H b i : ℤ):ℝ)| ≤ H := by
  let y := (H:ℝ)^i * ((H:ℝ)*b)
  have hy : |y-(⌊y⌋:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))]
    linarith [Int.lt_floor_add_one y]
  rw [Int.cast_mul,mul_assoc,← mul_sub,abs_mul]
  exact (mul_le_mul (small_digit hH _ _) hy (abs_nonneg _) (Nat.cast_nonneg _)).trans
    (le_of_eq (mul_one _))

theorem short_product (hH : 0 < H) {a b : ℝ}
    (ha : (H:ℝ)*|a| < (H:ℝ)^n) (hb : |b| ≤ 1) :
    |(H:ℝ)^2*(a*b) - ((∑ i : Fin n, digit H a i.val * mate H b i.val : ℤ):ℝ)| ≤
      ((n:ℝ)+1)*H := by
  let s := ∑ i ∈ range n, (digit H a i:ℝ) * (H:ℝ)^i
  have hu : |(H:ℝ)*b| ≤ H := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hb
  have h₁ : |(H:ℝ)^2*(a*b)-s*((H:ℝ)*b)| ≤ H := by
    rw [show (H:ℝ)^2*(a*b) = (H*a)*(H*b) by ring,← sub_mul,abs_mul]
    exact (mul_le_mul (digits hH ha) hu (abs_nonneg _) zero_le_one).trans
      (le_of_eq (one_mul _))
  rw [Fin.sum_univ_eq_sum_range (fun i => digit H a i * mate H b i)]
  refine (abs_sub_le _ (s*((H:ℝ)*b)) _).trans ?_
  have h₂ := (abs_sum_le_sum_abs (fun i => (digit H a i:ℝ)*(H:ℝ)^i*((H:ℝ)*b) -
    ((digit H a i * mate H b i:ℤ):ℝ)) (range n)).trans
    (sum_le_sum (fun i _ => window_error hH a b i))
  rw [sum_sub_distrib,← sum_mul,← Int.cast_sum,sum_const,card_range,nsmul_eq_mul] at h₂
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

end TensorCuts.BankBits
