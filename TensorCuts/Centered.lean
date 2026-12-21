module

public import TensorCuts.BandBudget

/-!
# Centered representatives and gain over the all-zero table

The original readout can be arbitrary, including different choices of
wrap count at every entry. Only the reduction uses centered residues.
-/

@[expose] public section

namespace TensorCuts.OneBit

open Finset TensorCuts.Weighted TensorCuts.Shortlist

variable {G : Type}

noncomputable def center (U : Scores G) : Scores G :=
  fun e => unsigned (U e + 1) - 1

theorem center_range (U : Scores G) (e : G × G) : |center U e| ≤ 1 := by
  unfold center
  exact abs_le.mpr (by constructor <;> linarith [unsigned_range (U e + 1)])

theorem center_grid (U : Scores G) : GridDifference 2 (center U) U := by
  intro e
  refine ⟨-⌊(U e+1)/2⌋,?_⟩
  rw [Int.cast_neg]
  unfold center unsigned
  ring

theorem integer_floor {j : ℤ} (hn : j ≠ 0) : 1 ≤ |j| := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [abs_of_neg h]
    omega
  · rw [abs_of_pos h]
    omega

theorem odd_distance (j : ℤ) : 1 ≤ |(j:ℝ)*2 - 1| := by
  have h : 1 ≤ |j*2-1| := integer_floor (by omega)
  exact_mod_cast h

theorem nearest {x y : ℝ} {j : ℤ} (hy : y-x = j*2) (hx : |x| ≤ 1) : x^2 ≤ y^2 := by
  have ht := abs_le.mp hx
  rcases lt_trichotomy j 0 with h|h|h
  · have hn : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have he : y ≤ -1 := by linarith
    nlinarith
  · subst j
    simp at hy
    rw [sub_eq_zero.mp hy]
  · have hn : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have he : 1 ≤ y := by linarith
    nlinarith

theorem nearest_one {x y : ℝ} {j : ℤ} (hy : y-x = j*2) (hx : |x| ≤ 1) :
    x^2 + 1 - 2*|x| ≤ (y-1)^2 := by
  have he : (j:ℝ)*2-1 = (y-1)-x := by linarith
  have hl := odd_distance j
  rw [he] at hl
  have hs : 1 - |x| ≤ |y-1| := by linarith [abs_sub (y-1) x]
  have hb := pow_le_pow_left₀ (sub_nonneg.mpr hx) hs 2
  rw [sq_abs] at hb
  nlinarith only [hb,sq_abs x]

theorem minimum_grid {x y : ℝ} {i j : ℤ} {b : ℕ}
    (h : x ≠ 0) (hy : y = j*(1/2^b:ℝ)) (hx : x-y = i*2) :
    1 ≤ 2^b*|x| := by
  have he : (2:ℝ)^b*x = (↑(j+i*2*2^b):ℝ) := by
    rw [show x = y+i*2 by linarith,hy]
    push_cast
    field_simp
  have hn : j+i*2*2^b ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at he
    exact (mul_ne_zero (by positivity) h) he
  have hb : 1 ≤ |j+i*2*2^b| := integer_floor hn
  have ht : 1 ≤ |(↑(j+i*2*2^b):ℝ)| := by exact_mod_cast hb
  rwa [← he,abs_mul,abs_of_nonneg (show 0 ≤ (2:ℝ)^b by positivity)] at ht

variable [Fintype G] [DecidableEq G]

theorem center_error (U : Scores G) :
    energy (center U) + Fintype.card G - 2*absoluteTrace (center U) ≤
      energy (fun e => U e - target e) := by
  have hd : diagonal (center U) + Fintype.card G - 2*absoluteTrace (center U) ≤
      diagonal (fun e => U e - target e) := by
    unfold diagonal absoluteTrace
    rw [show (Fintype.card G:ℝ) = ∑ _ : G, (1:ℝ) by simp, ← sum_add_distrib,
      mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    obtain ⟨j,hj⟩ := center_grid U (x,x)
    simp only [target,ite_true]
    exact nearest_one (j := -j) (by rw [Int.cast_neg]; linarith) (center_range U _)
  have ho : off (center U) ≤ off (fun e => U e - target e) := by
    refine sum_le_sum fun e _ => ?_
    by_cases h : e.1 = e.2
    · simp [h]
    obtain ⟨j,hj⟩ := center_grid U e
    simp only [target,h,ite_false,sub_zero]
    exact nearest (j := -j) (by rw [Int.cast_neg]; linarith) (center_range U _)
  rw [energy_split,energy_split]
  linarith

end TensorCuts.OneBit
