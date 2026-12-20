module

public import TensorCuts.Transport

/-!
# Arbitrary repetition periods

The leading part of each size forces the number of light items
in a full slot. The lower digits then force one item of each color.
Swapping one left bin with each right bin in turn imposes the period.
-/

@[expose] public section

namespace TensorCuts.Repetition

open Finset

variable {n d r : ℕ}

theorem unique_digits (hr : 1 < r) (v : Fin n → ℕ) (hv : ∀ i, v i < r)
    (h : ∑ i, v i * r^i.val = ∑ i : Fin n, r^i.val) : ∀ i, v i = 1 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    have e : v 0 + (∑ i : Fin n, v i.succ * r^i.val) * r =
        1 + (∑ i : Fin n, r^i.val) * r := by
      simpa only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ,
        ← mul_assoc, ← sum_mul] using h
    have z := congrArg (fun k : ℕ => k % r) e
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hv 0), Nat.mod_eq_of_lt hr] at z
    rw [z] at e
    have tail := ih (fun i => v i.succ) (fun i => hv i.succ)
      (Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (Nat.add_left_cancel e))
    exact Fin.cases z tail

def lead (d : ℕ) := d * (d+1)^(d-1)
def color (i : Fin d) := lead d + (d+1)^i.val

theorem palette_unique (hd : 2 ≤ d) (v : Fin d → ℕ)
    (eq : ∑ i, v i * color i = ∑ i : Fin d, color i) :
    ∀ i, v i = 1 := by
  let m := ∑ i, v i
  let p := (d+1)^(d-1)
  have hp : 0 < p := Nat.pow_pos (Nat.succ_pos _)
  have hl : 0 < lead d := Nat.mul_pos (by omega) hp
  have hpow (i : Fin d) : (d+1)^i.val ≤ p :=
    pow_le_pow_right₀ (by omega) (by omega)
  have small : ∑ i : Fin d, (d+1)^i.val < lead d := by
    have hi : ∑ i : Fin d, (d+1)^i.val < ∑ _i : Fin d, p := by
      apply sum_lt_sum (fun i _ => hpow i)
      refine ⟨⟨0, by omega⟩, mem_univ _, pow_lt_pow_right₀ (by omega) ?_⟩
      simp; omega
    simpa [lead, p] using hi
  have digits : ∑ i, v i * (d+1)^i.val ≤ m*p := by
    unfold m
    rw [sum_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hpow i)
  have total : m * lead d + ∑ i, v i * (d+1)^i.val =
      d * lead d + ∑ i : Fin d, (d+1)^i.val := by
    simpa only [m, color, mul_add, sum_add_distrib, ← sum_mul, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul] using eq
  have number : m = d := by
    rcases lt_trichotomy m d with h | h | h
    · have e := Nat.mul_le_mul_right (lead d) (show m+1 ≤ d by omega)
      rw [Nat.add_mul, one_mul] at e
      have hh : m*p < lead d := Nat.mul_lt_mul_of_pos_right h hp
      omega
    · exact h
    · have e := Nat.mul_le_mul_right (lead d) (show d+1 ≤ m by omega)
      rw [Nat.add_mul, one_mul] at e
      omega
  rw [number] at total
  refine unique_digits (r := d+1) (by omega) v ?_ (Nat.add_left_cancel total)
  intro i
  have le : v i ≤ m := single_le_sum (f := v) (fun j _ => Nat.zero_le _) (mem_univ i)
  omega

/-- K copies leave K light slots in each half. Each color gives the
same total K after exchanging the distinguished bin with right bin j. -/
theorem swap_period {K left other : ℕ} {right : Fin d → ℕ}
    (leftSum : left + other = K) (rightSum : ∑ j, right j = K)
    (swap : ∀ j, right j + other = K) :
    K = d*left := by
  have h : right = fun _ => left := funext fun j => by have := swap j; omega
  simpa [h] using rightSum.symm

theorem period_iff (hd : 0 < d) (K : ℕ) :
    (∃ (left other : ℕ) (right : Fin d → ℕ), left + other = K ∧
      (∑ j, right j) = K ∧ ∀ j, right j + other = K) ↔ d ∣ K := by
  constructor
  · rintro ⟨l,u,t,a,b,c⟩
    exact ⟨l, swap_period a b c⟩
  · rintro ⟨z,rfl⟩
    have h := Nat.le_mul_of_pos_left z hd
    refine ⟨z, d*z-z, fun _ => z, by omega, ?_, fun _ => by dsimp; omega⟩
    simp

end TensorCuts.Repetition

end
