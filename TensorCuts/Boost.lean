module

public import TensorCuts.RandomAccess

/-!
# Amplifying nonzero modular entries

One unit of score is the half-turn H of a 2H-element word.
The gain is the reduction in squared error relative to returning zero,
in integer units. Any nonzero linear form admits a coefficient translation
by a half-turn. This includes even residues.
-/

@[expose] public section

namespace TensorCuts.Shortlist

open Finset TensorCuts.Retrieval

variable {t : ℕ} {I J : Type}

def scale (t : ℕ) := 2^t

theorem word_lt (x : Word t) : x.val < 2*scale t := by
  simpa [scale, pow_succ, mul_comm] using ZMod.val_lt x

def half (t : ℕ) : Word t := (scale t : ℕ)

theorem half_value (t : ℕ) : (half t).val = scale t := by
  have hp : 0 < scale t := Nat.pow_pos (by decide)
  rw [half, ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [pow_succ]
  unfold scale at *
  omega

theorem unique_half {x : Word t} (hne : x ≠ 0) (h : x+x = 0) : x = half t := by
  have hx : x.val ≠ 0 := (ZMod.val_eq_zero x).not.mpr hne
  have hb := word_lt x
  have hz : (x.val + x.val) % (2*scale t) = 0 := by
    rw [mul_comm, scale, ← pow_succ, ← ZMod.val_add, h, ZMod.val_zero]
  apply ZMod.val_injective
  rw [half_value]
  by_cases ha : x.val + x.val < 2*scale t
  · rw [Nat.mod_eq_of_lt ha] at hz
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (show x.val + x.val - 2*scale t < 2*scale t by omega)] at hz
    omega

theorem reach_half {x : Word t} (hx : x ≠ 0) : ∃ a : Word t, a*x = half t := by
  have step (n : ℕ) (h : (2:Word t)^n*x = 0) : ∃ a : Word t, a*x = half t := by
    induction n with
    | zero => simp [hx] at h
    | succ n ih =>
      by_cases hn : (2:Word t)^n*x = 0
      · exact ih hn
      · refine ⟨2^n, unique_half hn ?_⟩
        rw [pow_succ' (2:Word t) n, mul_assoc, two_mul] at h
        exact h
  apply step (t+1)
  have hz : (2:Word t)^(t+1) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^(t+1))
  rw [hz, zero_mul]

def gain (x : Word t) := x.val * (2*scale t - x.val)

theorem loss_identity (x : Word t) :
    gain x + (x.val-scale t + (scale t-x.val))^2 = (scale t)^2 := by
  have hb := word_lt x
  unfold gain
  rcases le_total x.val (scale t) with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    zify [h, hb.le]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    zify [h, hb.le]
    ring

theorem paired_gain (x : Word t) : (scale t)^2 ≤ gain x + gain (x+half t) := by
  have hb := word_lt x
  have hv : (x+half t).val = (x.val + scale t) % (2*scale t) := by
    rw [ZMod.val_add, half_value, mul_comm (2:ℕ) (scale t), scale, ← pow_succ]
  have hc := word_lt (x+half t)
  unfold gain
  by_cases h : x.val < scale t
  · rw [Nat.mod_eq_of_lt (by omega)] at hv
    rw [hv] at hc ⊢
    zify [hb.le, hc.le]
    nlinarith
  · rw [Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (show x.val + scale t - 2*scale t < 2*scale t by omega)] at hv
    have he : (x+half t).val + scale t = x.val := by omega
    zify [hb.le, hc.le]
    nlinarith

variable [Fintype I]

def mix (c a : I → Word t) : Word t := ∑ i, c i * a i

theorem shift_mix (a : I → Word t) (ha : ∃ i, a i ≠ 0) :
    ∃ d : I → Word t, ∀ c : I → Word t, mix (c+d) a = mix c a + half t := by
  classical
  obtain ⟨i,hi⟩ := ha
  obtain ⟨b,hb⟩ := reach_half hi
  refine ⟨fun j => if j = i then b else 0, fun c => ?_⟩
  simp [mix, add_mul, sum_add_distrib, ite_mul, hb]

theorem gain_sum [DecidableEq I] (a : I → Word t) (ha : ∃ i, a i ≠ 0) :
    Fintype.card (I → Word t) * scale t ^ 2 ≤ 2 * ∑ c, gain (mix c a) := by
  classical
  obtain ⟨d,hd⟩ := shift_mix a ha
  have he : (∑ c : I → Word t, gain (mix (c+d) a)) = ∑ c, gain (mix c a) :=
    Equiv.sum_comp (Equiv.addRight d) (fun c => gain (mix c a))
  have h := sum_le_sum (s := univ) (fun (c : I → Word t) _ =>
    show scale t ^ 2 ≤ gain (mix c a) + gain (mix (c+d) a) from
      by rw [hd]; exact paired_gain _)
  rwa [sum_add_distrib, he, ← two_mul, sum_const, card_univ, smul_eq_mul] at h

theorem many_hits [Fintype J] (a : J → I → Word t) (S : Finset J)
    (hs : ∀ j ∈ S, ∃ i, a j i ≠ 0) :
    ∃ c : I → Word t, S.card * scale t ^ 2 ≤ 2 * ∑ j, gain (mix c (a j)) := by
  classical
  have hb : (∑ _c : I → Word t, S.card * scale t ^ 2) ≤
      ∑ c, 2 * ∑ j, gain (mix c (a j)) := by
    calc
      _ = ∑ _j ∈ S, Fintype.card (I → Word t) * scale t ^ 2 := by
        simp [mul_left_comm]
      _ ≤ ∑ j ∈ S, 2 * ∑ c, gain (mix c (a j)) :=
        sum_le_sum fun j hj => gain_sum (a j) (hs j hj)
      _ ≤ ∑ j, 2 * ∑ c, gain (mix c (a j)) :=
        sum_le_sum_of_subset (subset_univ S)
      _ = _ := by simp only [← mul_sum]; rw [sum_comm]
  obtain ⟨c,_,hc⟩ := exists_le_of_sum_le univ_nonempty hb
  exact ⟨c,hc⟩

end TensorCuts.Shortlist
