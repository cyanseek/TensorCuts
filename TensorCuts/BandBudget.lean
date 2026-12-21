module

public import TensorCuts.BandScale

/-!
# Rounded budgets for the one-bit cosine reduction
-/

@[expose] public section

namespace TensorCuts.OneBit

open Finset TensorCuts.Weighted TensorCuts.Shortlist

theorem band_budget {N H : ℕ} {D V c : ℝ}
    (hp : 0 < H) (hn : H ≤ N) (hd : 0 ≤ D) (hv : 0 ≤ V)
    (hh : H ≤ 4*c^2*D) :
    ∃ r k : ℕ, 0 < k ∧ N ≤ r*H ∧ 16*r*c^2*V ≤ k*(N:ℝ) ∧
      (r:ℝ)*k*H^2 ≤ 64*N*c^2*(D+V) := by
  have hpos : (0:ℝ) < N := by exact_mod_cast hp.trans_le hn
  let r := N/H+1
  have hr : N ≤ r*H := by
    unfold r
    rw [Nat.succ_mul, Nat.mul_comm (N/H)]
    have hm := Nat.mod_add_div N H
    have ht := Nat.mod_lt N hp
    omega
  have ht : (r:ℝ)*H ≤ 2*N := by
    have h : r*H ≤ 2*N := by
      unfold r
      rw [Nat.succ_mul,Nat.mul_comm (N/H)]
      have hb := Nat.mul_div_le N H
      omega
    exact_mod_cast h
  obtain ⟨k,hk,hl,hu⟩ := round_up (16*r*c^2*V/N) (by positivity)
  refine ⟨r,k,hk,hr,((div_lt_iff₀ hpos).mp hl).le,?_⟩
  have hx : (k:ℝ)*N ≤ 16*r*c^2*V + N := by
    have h : (k:ℝ)-1 ≤ 16*r*c^2*V/N := by linarith
    linarith only [(le_div_iff₀ hpos).mp h]
  apply le_of_mul_le_mul_right _ hpos
  linarith only [
    mul_le_mul_of_nonneg_left hx (show 0 ≤ (r:ℝ)*H^2 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
      (show 0 ≤ 16*c^2*V by positivity),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (N:ℝ)*H by positivity),
    mul_le_mul_of_nonneg_left hh (sq_nonneg (N:ℝ)),
    show 0 ≤ (N:ℝ)^2*c^2*D by positivity]

variable {G : Type} [Fintype G] [DecidableEq G]

theorem scaled_budget (U : Scores G) (b : ℕ) (ht : 0 < absoluteTrace U)
    (rangeU : ∀ x, |U (x,x)| ≤ 1)
    (grid : ∀ x, U (x,x) ≠ 0 → 1 ≤ 2^b*|U (x,x)|) :
    ∃ c r k : ℕ, 0 < k ∧ Fintype.card G ≤ r*(band U c).card ∧
      16 * r * (c:ℝ)^2 * off U ≤ k*(Fintype.card G:ℝ) ∧
      (r:ℝ)*k*absoluteTrace U ^ 2 ≤ 64*(b+1:ℝ)^2*Fintype.card G*energy U := by
  obtain ⟨c,hc,ha⟩ := choose_band U b rangeU grid
  have hp : 0 < (band U c).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at ha
    exact (not_lt.mpr ha) (by positivity)
  have hd : 0 ≤ diagonal U := sum_nonneg (fun _ _ => sq_nonneg _)
  have hv : 0 ≤ off U := sum_nonneg (fun _ _ => by split <;> positivity)
  obtain ⟨r,k,hk,hr,hl,hu⟩ := band_budget hp (card_le_univ _) hd hv (band_energy U c)
  refine ⟨c,r,k,hk,hr,hl,?_⟩
  rw [energy_split]
  apply le_of_mul_le_mul_right _ (show 0 < (c:ℝ)^2 by positivity)
  linarith only [
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2)
      (show (0:ℝ) ≤ r*(k:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hu (sq_nonneg (b+1:ℝ))]

end TensorCuts.OneBit
