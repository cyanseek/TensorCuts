module

public import TensorCuts.Transport

/-!
# Folding product lists on a fixed grid

At a fixed address a product channel supplies a pair of digits. Encode
each group with opposite digit orders, padding unused positions with
zeros. The exponent n denotes the group capacity minus one.
-/

@[expose] public section

namespace TensorCuts.Fold

open Finset

abbrev Digits := List (ℕ × ℕ)

def left (H : ℕ) : Digits → ℕ
  | [] => 0
  | (a, _) :: xs => a + H * left H xs

def right (H : ℕ) : ℕ → Digits → ℕ
  | _, [] => 0
  | n, (_, b) :: xs => b * H ^ n + right H (n - 1) xs

def dot : Digits → ℕ
  | [] => 0
  | (a, b) :: xs => a * b + dot xs

def Fits (K n : ℕ) (xs : Digits) : Prop :=
  xs.length ≤ n + 1 ∧ ∀ p ∈ xs, p.1 ≤ K ∧ p.2 ≤ K

variable {H M K n : ℕ} {xs : Digits}

theorem right_bound (hH : 1 < H) (h : Fits K n xs) :
    (H - 1) * right H n xs + K ≤ K * H ^ (n + 1) := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [] => simpa [right] using Nat.le_mul_of_pos_right K (show 0 < H by omega)
    | (a, b) :: xs =>
      have hb : b ≤ K := (h.2 (a,b) (by simp)).2
      have hz : xs = [] := by simpa using h.1
      subst xs
      simp only [right, pow_zero, mul_one, add_zero, zero_add, pow_one]
      have hh := Nat.sub_add_cancel (show 1 ≤ H by omega)
      nlinarith only [Nat.mul_le_mul_left (H - 1) hb, congrArg (K * ·) hh]
  | succ n ih =>
    match xs with
    | [] =>
      simpa [right] using Nat.le_mul_of_pos_right K
        (show 0 < H ^ (n + 1 + 1) from pow_pos (by omega) _)
    | (a, b) :: xs =>
      have hb : b ≤ K := (h.2 (a,b) (by simp)).2
      have hx : Fits K n xs := ⟨by simpa using h.1, fun p hp => h.2 p (by simp [hp])⟩
      rw [right, Nat.add_sub_cancel, pow_succ _ (n + 1)]
      have hh := Nat.sub_add_cancel (show 1 ≤ H by omega)
      nlinarith only [ih hx, Nat.mul_le_mul_left ((H - 1) * H ^ (n + 1)) hb,
        congrArg (K * H ^ (n + 1) * ·) hh]

/-- A single product gives the desired dot product, an integral multiple
of the scaled modulus, and a nonnegative tail. Count actual positions. -/
theorem group_split (hH : 1 < H) (hM : M ∣ H) (h : Fits K n xs) :
    ∃ w t : ℕ, left H xs * right H n xs = (dot xs + M * w) * H ^ n + t ∧
      (H - 1) * t ≤ xs.length * K ^ 2 * H ^ n := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [] => exact ⟨0, 0, by simp [left, right, dot]⟩
    | (a, b) :: xs =>
      have hz : xs = [] := by simpa using h.1
      subst xs
      exact ⟨0, 0, by simp [left, right, dot]⟩
  | succ n ih =>
    match xs with
    | [] => exact ⟨0, 0, by simp [left, right, dot]⟩
    | (a, b) :: xs =>
      have ha : a ≤ K := (h.2 (a,b) (by simp)).1
      have hx : Fits K n xs := ⟨by simpa using h.1, fun p hp => h.2 p (by simp [hp])⟩
      obtain ⟨w,t,eq,bd⟩ := ih hx
      obtain ⟨u, hu⟩ := hM
      refine ⟨w + u * left H xs * b, a * right H n xs + H * t, ?_, ?_⟩
      · rw [left, right, Nat.add_sub_cancel, dot, pow_succ]
        linear_combination (left H xs * b * H ^ n * H) * hu + H * eq
      · have rb := right_bound hH hx
        have low : (H - 1) * (a * right H n xs) ≤ K ^ 2 * H ^ (n + 1) := by
          calc
            _ = a * ((H - 1) * right H n xs) := by ring
            _ ≤ K * (K * H ^ (n + 1)) := Nat.mul_le_mul ha (by omega)
            _ = _ := by ring
        rw [List.length_cons, mul_add]
        calc
          _ ≤ K ^ 2 * H ^ (n + 1) + H * (xs.length * K ^ 2 * H ^ n) :=
            Nat.add_le_add low (by rw [mul_left_comm]; exact Nat.mul_le_mul_left H bd)
          _ = _ := by rw [pow_succ]; ring

variable {I : Type} [Fintype I]

def raw (H n : ℕ) (g : I → Digits) : ℕ :=
  ∑ i, left H (g i) * right H n (g i)

theorem split (hH : 1 < H) (hM : M ∣ H) {g : I → Digits}
    (hg : ∀ i, Fits K n (g i)) :
    ∃ w t : ℕ, raw H n g = ((∑ i, dot (g i)) + M * w) * H ^ n + t ∧
      (H - 1) * t ≤ (∑ i, (g i).length) * K ^ 2 * H ^ n := by
  choose w t eq bd using fun i => group_split hH hM (hg i)
  refine ⟨∑ i, w i, ∑ i, t i, ?_, ?_⟩
  · simp only [raw, eq, sum_add_distrib, ← sum_mul, ← mul_sum]
  · simp only [mul_sum, sum_mul]
    exact sum_le_sum fun i _ => bd i

/-- Decode by the least nonnegative remainder. The headroom assumption
prevents the fractional tail from changing the intended integer. -/
theorem decode (hH : 1 < H) (hM : M ∣ H) {g : I → Digits}
    (hg : ∀ i, Fits K n (g i)) {y : ℕ} (hy : y < M)
    (hc : (∑ i, dot (g i)) % M = y)
    (hr : (∑ i, (g i).length) * K ^ 2 < H - 1) :
    ∃ t : ℕ, raw H n g % (M * H ^ n) = y * H ^ n + t ∧ t < H ^ n ∧
      (H - 1) * t ≤ (∑ i, (g i).length) * K ^ 2 * H ^ n := by
  obtain ⟨w,t,eq,bd⟩ := split hH hM hg
  have hp : 0 < H ^ n := pow_pos (by omega) _
  have ht : t < H ^ n :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt bd (Nat.mul_lt_mul_of_pos_right hr hp))
  refine ⟨t, ?_, ht, bd⟩
  let r := ∑ i, dot (g i)
  have he : y + M * (r / M) = r := by
    rw [← hc]; exact Nat.mod_add_div _ _
  have hlt : y * H ^ n + t < M * H ^ n := by
    have h := Nat.mul_le_mul_right (H ^ n) hy
    rw [Nat.succ_mul] at h
    omega
  have hh : raw H n g = (y * H ^ n + t) + (M * H ^ n) * (r / M + w) := by
    rw [eq]
    change (r + M * w) * H ^ n + t = _
    linear_combination (H ^ n) * he.symm
  rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

abbrev Signed := List (ℤ × ℤ)

def digit (M : ℕ) (z : ℤ) := (z % (M : ℤ)).toNat

def reduce (M : ℕ) (zs : Signed) : Digits :=
  zs.map fun p => (digit M p.1, digit M p.2)

def signedDot : Signed → ℤ
  | [] => 0
  | (a, b) :: zs => a * b + signedDot zs

theorem digit_bound (hm : 0 < M) (z : ℤ) : digit M z ≤ M - 1 := by
  unfold digit
  have h := Int.emod_lt_of_pos z (show (0 : ℤ) < M by omega)
  omega

theorem digit_congr (hm : 0 < M) (z : ℤ) : (digit M z : ℤ) ≡ z [ZMOD (M : ℤ)] := by
  unfold digit Int.ModEq
  rw [Int.toNat_of_nonneg (Int.emod_nonneg z (by omega)), Int.emod_emod]

theorem reduce_congr (hm : 0 < M) (zs : Signed) :
    (dot (reduce M zs) : ℤ) ≡ signedDot zs [ZMOD (M : ℤ)] := by
  induction zs with
  | nil => simp [dot, reduce, signedDot]
  | cons p zs ih =>
    obtain ⟨a,b⟩ := p
    simp only [reduce, List.map_cons, dot, signedDot, Nat.cast_add, Nat.cast_mul]
    exact ((digit_congr hm a).mul (digit_congr hm b)).add ih

omit [Fintype I] in
theorem sum_congr (hm : 0 < M) (g : I → Signed) (s : Finset I) :
    (↑(∑ i ∈ s, dot (reduce M (g i))) : ℤ) ≡
      (∑ i ∈ s, signedDot (g i)) [ZMOD (M : ℤ)] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, Nat.cast_add]
    exact (reduce_congr hm _).add ih

/-- Entrywise transformation for arbitrarily large signed integer factors.
The output uses the same decoder for every target in [0,M). -/
theorem signed_decode (hH : 1 < H) (hM : M ∣ H) {g : I → Signed}
    (hg : ∀ i, (g i).length ≤ n + 1) {y : ℕ} (hy : y < M)
    (hc : (∑ i, signedDot (g i)) ≡ (y : ℤ) [ZMOD (M : ℤ)])
    (hr : (∑ i, (g i).length) * (M - 1) ^ 2 < H - 1) :
    ∃ t : ℕ, raw H n (fun i => reduce M (g i)) % (M * H ^ n) = y * H ^ n + t ∧
      t < H ^ n ∧ (H - 1) * t ≤ (∑ i, (g i).length) * (M - 1) ^ 2 * H ^ n := by
  have hm : 0 < M := by omega
  have hf : ∀ i, Fits (M - 1) n (reduce M (g i)) := by
    intro i
    refine ⟨by simpa [reduce] using hg i, ?_⟩
    intro p hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨digit_bound hm _, digit_bound hm _⟩
  have h0 := Int.natCast_modEq_iff.mp ((sum_congr hm g univ).trans hc)
  unfold Nat.ModEq at h0
  rw [Nat.mod_eq_of_lt hy] at h0
  have h1 : (∑ i, (reduce M (g i)).length) * (M - 1) ^ 2 < H - 1 := by
    simpa [reduce] using hr
  simpa only [reduce, List.length_map] using decode hH hM hf hy h0 h1

end TensorCuts.Fold

end
