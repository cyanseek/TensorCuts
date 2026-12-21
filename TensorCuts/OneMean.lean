module

public import TensorCuts.Coefficients

/-!
# A table with constant one-bit error improvement

Copies can be completely dependent. Only the linear coefficients vary.
The hypotheses are a half-cover on the diagonal at scale [1/2,1] and
a bound on the sum of the off-diagonal energies.
-/

@[expose] public section

namespace TensorCuts.OneBit

open Finset TensorCuts.Weighted

variable {T G : Type} [Fintype T] [DecidableEq T] [Fintype G]

noncomputable def combined (s : Seeds T) (U : T → Scores G) : Scores G :=
  fun e => dot s (fun i => U i e)

theorem gain_total (U : T → Scores G) (C : Finset G)
    (hc : Fintype.card G ≤ 2*C.card)
    (hit : ∀ x ∈ C, ∃ i, 1/2 ≤ |U i (x,x)| ∧ |U i (x,x)| ≤ 1) :
    (Fintype.card (Seeds T):ℝ) * Fintype.card G ≤
      8 * ∑ s, ∑ x, reward (combined s U (x,x)) := by
  have hp (x : G) (hx : x ∈ C) : (Fintype.card (Seeds T):ℝ) ≤
      4*∑ s, reward (combined s U (x,x)) := by
    obtain ⟨i,hl,hu⟩ := hit x hx
    exact average_reward (fun i => U i (x,x)) i hl hu
  have he := sum_le_sum hp
  rw [sum_const,nsmul_eq_mul,← mul_sum] at he
  have hh : (∑ x ∈ C, ∑ s, reward (combined s U (x,x))) ≤
      ∑ x, ∑ s, reward (combined s U (x,x)) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ =>
      reward_nonneg _)
  have hl : (Fintype.card G:ℝ) ≤ 2*C.card := by exact_mod_cast hc
  rw [sum_comm]
  linarith only [he,hh,mul_le_mul_of_nonneg_left hl
    (show (0:ℝ) ≤ Fintype.card (Seeds T) by positivity)]

variable [DecidableEq G]

theorem off_total (U : T → Scores G) :
    ∑ s, off (combined s U) ≤ Fintype.card (Seeds T) * ∑ i, off (U i) := by
  unfold off
  rw [sum_comm, sum_comm (s := (univ : Finset T)), mul_sum]
  refine sum_le_sum fun e _ => ?_
  by_cases h : e.1 = e.2
  · simp [h]
  · simp only [h,ite_false,combined]
    exact average_energy (fun i => U i e)

theorem fixed_choice (U : T → Scores G) (C : Finset G)
    (hc : Fintype.card G ≤ 2*C.card)
    (hit : ∀ x ∈ C, ∃ i, 1/2 ≤ |U i (x,x)| ∧ |U i (x,x)| ≤ 1)
    (low : 16 * ∑ i, off (U i) ≤ Fintype.card G) :
    ∃ s : Seeds T,
      16 * energy (fun e => decode (combined s U) e - target e) ≤ 15 * Fintype.card G := by
  have he : (∑ s : Seeds T, 16 * energy (fun e => decode (combined s U) e - target e)) ≤
      ∑ _s : Seeds T, (15:ℝ)*Fintype.card G := by
    simp only [decode_loss, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul]
    linarith only [gain_total U C hc hit,off_total U,
      mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ Fintype.card (Seeds T) by positivity)]
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le univ_nonempty he
  exact ⟨s,hs⟩

end TensorCuts.OneBit
