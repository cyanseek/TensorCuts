module

public import TensorCuts.Centered

/-!
# From arbitrary one-bit improvement to fixed error

The width multiplier times the squared-error gain is bounded by
64 (b+1)^2, where b counts fractional bits.
-/

@[expose] public section

namespace TensorCuts.OneBit

open Finset TensorCuts.Weighted TensorCuts.Shortlist

variable {G : Type} [Fintype G] [DecidableEq G]

noncomputable def saved (U : Scores G) :=
  (Fintype.card G:ℝ) - energy (fun e => U e - target e)

theorem absolute_bound (U : Scores G) :
    saved U * energy (center U) ≤ absoluteTrace (center U)^2 := by
  have hp : 0 ≤ energy (center U) := sum_nonneg (fun _ _ => sq_nonneg _)
  unfold saved
  linarith only [mul_le_mul_of_nonneg_right (center_error U) hp,
    sq_nonneg (absoluteTrace (center U)-energy (center U))]

theorem useful_center (U : Scores G) (hg : 0 < saved U) :
    0 < absoluteTrace (center U) ∧ 0 < energy (center U) := by
  have hp : 0 ≤ energy (center U) := sum_nonneg (fun _ _ => sq_nonneg _)
  unfold saved at hg
  have hs : 0 < absoluteTrace (center U) := by linarith [center_error U]
  refine ⟨hs,?_⟩
  by_contra! bad
  have he := le_antisymm bad hp
  have hz (x : G) : center U (x,x) = 0 := by
    have hl := single_le_sum (s := univ) (f := fun e => center U e ^ 2)
      (fun e _ => sq_nonneg _) (mem_univ (x,x))
    change _ ≤ energy (center U) at hl
    nlinarith
  simp [absoluteTrace,hz] at hs

variable {I A J : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [AddCommGroup A] [Fintype J] {M : J → Type} [∀ j, Fintype (M j)]

theorem one_bit_amplify {s : J → I → Bool} {l g : Factors M (I → A)}
    {U : Scores (I → A)} {b : ℕ}
    (grid : GridDifference (1/2^b) (rawTable s l g) 0)
    (wrap : GridDifference 2 U (rawTable s l g))
    (ht : 0 < absoluteTrace (center U)) :
    ∃ (k : ℕ) (T : Finset (I → A))
      (f f' : Factors (fun j => T × Fin k × M j) (I → A)) (V : Scores (I → A)),
      (T.card:ℝ)*k*absoluteTrace (center U)^2 ≤
        64*(b+1:ℝ)^2*Fintype.card (I → A)*energy (center U) ∧
      GridDifference (1/2^b) (rawTable s f f') 0 ∧
      GridDifference 2 V (rawTable s f f') ∧
      16 * energy (fun e => V e - target e) ≤ 15 * Fintype.card (I → A) := by
  have hw := grid_trans (center_grid U) wrap
  have hd (x : I → A) (hx : center U (x,x) ≠ 0) :
      1 ≤ 2^b*|center U (x,x)| := by
    obtain ⟨i,hi⟩ := hw (x,x)
    obtain ⟨j,hj⟩ := grid (x,x)
    simp only [Pi.zero_apply,sub_zero] at hj
    exact minimum_grid hx hj hi
  obtain ⟨c,r,k,hk,hr,he,hp⟩ := scaled_budget _ b ht (fun x => center_range U _) hd
  let _ : NeZero k := ⟨hk.ne'⟩
  have hh : 16 * r * (c:ℝ)^2 * off (center U) ≤
      Fintype.card (Fin k) * (Fintype.card (I → A):ℝ) := by simpa using he
  obtain ⟨T,f,f',V,hn,hg,hv,hd'⟩ := band_to_lookup (Fin k) grid hw c r hr hh
  refine ⟨k,T,f,f',V,?_,hg,hv,hd'⟩
  have hj : (T.card:ℝ) ≤ r := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)) (sq_nonneg _)).trans hp

theorem gain_to_lookup {s : J → I → Bool} {l g : Factors M (I → A)}
    {U : Scores (I → A)} {b : ℕ}
    (grid : GridDifference (1/2^b) (rawTable s l g) 0)
    (wrap : GridDifference 2 U (rawTable s l g))
    (improves : 0 < saved U) :
    ∃ (k : ℕ) (T : Finset (I → A))
      (f f' : Factors (fun j => T × Fin k × M j) (I → A)) (V : Scores (I → A)),
      (T.card:ℝ)*k*saved U ≤ 64*(b+1:ℝ)^2*Fintype.card (I → A) ∧
      GridDifference (1/2^b) (rawTable s f f') 0 ∧
      GridDifference 2 V (rawTable s f f') ∧
      16 * energy (fun e => V e - target e) ≤ 15 * Fintype.card (I → A) := by
  obtain ⟨ht,he⟩ := useful_center U improves
  obtain ⟨k,T,f,f',V,hw,hg,hv,hl⟩ := one_bit_amplify grid wrap ht
  refine ⟨k,T,f,f',V,?_,hg,hv,hl⟩
  apply le_of_mul_le_mul_right _ he
  rw [mul_assoc ((T.card:ℝ)*k)]
  exact (mul_le_mul_of_nonneg_left (absolute_bound U) (by positivity)).trans hw

end TensorCuts.OneBit
