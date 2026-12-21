module

public import TensorCuts.BitBudget
public import TensorCuts.Banks

/-!
# Reverse direction with a separate precision for each bank

Group an integer factorization, then bound the denominator, the
unwrapped magnitude, and the tail at the same time.
-/

@[expose] public section

namespace TensorCuts.BankBits

open Finset TensorCuts.Fold

variable {H M n r m : ℕ} {xs : Digits}

theorem left_small (hh : 1 < H) (hf : Fits (H-1) n xs) : left H xs < H^(n+1) := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [] => simpa [left] using (show 0 < H by omega)
    | (a,b)::ys =>
      have h : a ≤ H-1 := (hf.2 (a,b) (by simp)).1
      have hz : ys = [] := by simpa using hf.1
      subst ys
      simp [left]
      omega
  | succ n ih =>
    match xs with
    | [] => exact pow_pos (by omega) _
    | (a,b)::ys =>
      have h : a ≤ H-1 := (hf.2 (a,b) (by simp)).1
      have hs : Fits (H-1) n ys :=
        ⟨by simpa using hf.1,fun p hp => hf.2 p (by simp [hp])⟩
      have hu := Nat.mul_le_mul_left H (ih hs)
      rw [Nat.mul_succ] at hu
      rw [left,pow_succ' _ (n+1)]
      omega

theorem right_small (hh : 1 < H) (hf : Fits (H-1) n xs) :
    right H n xs < H^(n+1) := by
  have ht := right_bound hh hf
  exact Nat.lt_of_mul_lt_mul_left (show (H-1)*right H n xs < (H-1)*H^(n+1) by omega)

def packed (H M : ℕ) (P : Groups r m n) (a b : Fin r → ℤ) :=
  ∑ u, lhs H M (P.terms u) a * rhs H M n (P.terms u) b

theorem pack_entry (hh : 1 < H) (hm : 0 < M) (hd : M ∣ H) (P : Groups r m n)
    (a b : Fin r → ℤ) :
    packed H M P a b ≤ m * H^(n+1) * H^(n+1) ∧
    ∃ (z : ℤ) (e : ℕ),
      (packed H M P a b : ℤ) = ((∑ k, a k * b k) + (M:ℤ)*z) * (H:ℤ)^n + e ∧
      (H-1)*e ≤ r*(M-1)^2*H^n := by
  let g (u : Fin m) := pairs (P.terms u) a b
  have hf (u : Fin m) : Fits (M-1) n (reduce M (g u)) := by
    refine ⟨by simpa [g,pairs,reduce] using P.size u,?_⟩
    intro p hp
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨digit_bound hm _,digit_bound hm _⟩
  have he : packed H M P a b = Fold.raw H n (fun u => reduce M (g u)) := by
    simp only [packed,Fold.raw,g,pair_left,pair_right]
  rw [he]
  constructor
  · have ht := Nat.le_of_dvd (by omega : 0 < H) hd
    have hu (u : Fin m) : Fits (H-1) n (reduce M (g u)) := by
      refine ⟨(hf u).1,?_⟩
      intro p hp
      obtain ⟨h1,h2⟩ := (hf u).2 p hp
      exact ⟨h1.trans (by omega),h2.trans (by omega)⟩
    refine le_trans (sum_le_sum (fun u _ =>
      Nat.mul_le_mul (left_small hh (hu u)).le (right_small hh (hu u)).le)) ?_
    simp [mul_assoc]
  · obtain ⟨w,e,hwe,hb⟩ := Fold.split hh hd hf
    have hz := (Fold.sum_congr hm g univ).symm
    simp only [g,pair_dot,P.sum_eq] at hz
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hz
    refine ⟨k+w,e,?_,by simpa [g,pairs,reduce,P.count] using hb⟩
    have hk' : ((∑ i, dot (reduce M (g i)) : ℕ):ℤ) =
        (∑ i, a i*b i)+(M:ℤ)*k := by
      change ((∑ i, dot (reduce M (g i)) : ℕ):ℤ) - (∑ i, a i*b i) = (M:ℤ)*k at hk
      linarith
    rw [hwe, Nat.cast_add,Nat.cast_mul,Nat.cast_add,hk',Nat.cast_mul,Nat.cast_pow]
    ring

theorem bank_lift (hh : 1 < H) (hm : 0 < M) (hd : M ∣ H) (P : Groups r m n)
    (a b : Fin r → ℤ) :
    (packed H M P a b:ℝ) / (H:ℝ)^n ≤ (m:ℝ)*H^(n+2) ∧
    ∃ (z : ℤ) (e : ℝ), 0 ≤ e ∧ ((H:ℝ)-1)*e ≤ (r:ℝ)*((M:ℝ)-1)^2 ∧
      (packed H M P a b:ℝ)/(H:ℝ)^n =
        ((∑ k, a k * b k : ℤ):ℝ) + (M:ℝ)*z + e := by
  obtain ⟨hs,z,e,he,hb⟩ := pack_entry hh hm hd P a b
  have h0 : 0 < H := by omega
  have hp : (0:ℝ) < (H:ℝ)^n := by positivity
  constructor
  · apply (div_le_iff₀ hp).mpr
    have hs' : (packed H M P a b:ℝ) ≤ (m:ℝ)*H^(n+1)*H^(n+1) := by exact_mod_cast hs
    exact hs'.trans (le_of_eq (by ring))
  · refine ⟨z,(e:ℝ)/(H:ℝ)^n,by positivity,?_,?_⟩
    · rw [← mul_div_assoc,div_le_iff₀ hp]
      have h := Nat.cast_le (α := ℝ) |>.mpr hb
      simpa [Nat.cast_sub (show 1 ≤ H by omega),Nat.cast_sub hm] using h
    · have ht := congrArg (fun x : ℤ => (x:ℝ)) he
      simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at ht
      rw [ht,add_div,mul_div_cancel_right₀ _ hp.ne']

end TensorCuts.BankBits
