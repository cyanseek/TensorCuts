module

public import TensorCuts.WeightedChannels

/-!
# Ordinary squared gain for a two-periodic readout

Two points whose difference has absolute value between 1/2 and 1
cannot both read close to zero modulo two. The gain is measured on
the diagonal relative to predicting zero.
-/

@[expose] public section

namespace TensorCuts.OneBit

open Finset TensorCuts.Weighted

noncomputable def unsigned (x : ℝ) := x - 2 * ⌊x/2⌋

noncomputable def reward (x : ℝ) := 1 - (unsigned x - 1)^2

theorem unsigned_range (x : ℝ) : 0 ≤ unsigned x ∧ unsigned x < 2 := by
  unfold unsigned
  constructor <;> linarith only [Int.floor_le (x/2), Int.lt_floor_add_one (x/2)]

theorem nearby (x : ℝ) : ∃ j : ℤ, |x-2*j| ≤ reward x := by
  have hx := unsigned_range x
  by_cases h : unsigned x ≤ 1
  · refine ⟨⌊x/2⌋,?_⟩
    change |unsigned x| ≤ reward x
    rw [abs_of_nonneg hx.1,reward]
    nlinarith [hx.1]
  · refine ⟨⌊x/2⌋+1,?_⟩
    rw [Int.cast_add,Int.cast_one, mul_add, mul_one, ← sub_sub]
    change |unsigned x - 2| ≤ reward x
    rw [abs_of_nonpos (by linarith [hx.2] : unsigned x - 2 ≤ 0),reward]
    nlinarith [hx.2]

theorem reward_nonneg (x : ℝ) : 0 ≤ reward x := by
  obtain ⟨j,hj⟩ := nearby x
  exact (abs_nonneg _).trans hj

theorem paired_reward {x y : ℝ} (hl : 1/2 ≤ |x-y|) (hu : |x-y| ≤ 1) :
    1/2 ≤ reward x + reward y := by
  obtain ⟨i,hi⟩ := nearby x
  obtain ⟨j,hj⟩ := nearby y
  have hh := (abs_sub (x-2*i) (y-2*j)).trans (add_le_add hi hj)
  apply le_trans _ hh
  rcases lt_trichotomy i j with h|h|h
  · have hij : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    apply le_trans _ (le_abs_self _)
    linarith only [hij,(abs_le.mp hu).1]
  · subst j
    simpa only [sub_sub_sub_cancel_right] using hl
  · have hij : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    apply le_trans _ (neg_le_abs _)
    linarith only [hij,(abs_le.mp hu).2]

variable {G : Type} [DecidableEq G]

noncomputable def decode (U : Scores G) : Scores G :=
  fun e => if e.1 = e.2 then unsigned (U e) else U e

theorem decode_grid (U : Scores G) : GridDifference 2 (decode U) U := by
  intro e
  unfold decode
  split
  · refine ⟨-⌊U e/2⌋,?_⟩
    rw [Int.cast_neg,unsigned]
    ring
  · exact ⟨0,by simp⟩

variable [Fintype G]

theorem decode_loss (U : Scores G) :
    energy (fun e => decode U e - target e) =
      Fintype.card G - (∑ x, reward (U (x,x))) + off U := by
  rw [energy_split]
  congr 1
  · unfold diagonal
    rw [show (Fintype.card G:ℝ) = ∑ _ : G, (1:ℝ) by simp, ← sum_sub_distrib]
    exact sum_congr rfl (fun x _ => by simp [decode,target,reward])
  · unfold off
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e.1 = e.2 <;> simp [decode,target,h]

end TensorCuts.OneBit
