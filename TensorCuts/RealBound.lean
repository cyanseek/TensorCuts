module

public import TensorCuts.RealTower

/-! An explicit all-size integer inequality for the number of real bilinear squares. -/
@[expose] public section
noncomputable section
namespace TensorCuts.RealTower

open Finset
open scoped Classical

def bitsNeeded (n : ℕ) := Nat.log 2 n + 1

def extent (k : ℕ) := (2*k+1)*2^k

theorem select (m : ℕ) (hm : 6 ≤ m) :
    ∃ k : ℕ, 0 < k ∧ extent k ≤ m ∧ m < extent (k+1) ∧ k ≤ Nat.log 2 m := by
  let fits := fun j => extent j ≤ m
  have f : fits 1 := hm
  let k := Nat.findGreatest fits m
  have h : extent k ≤ m := Nat.findGreatest_spec (show 1 ≤ m by omega) f
  have p : 2^k ≤ m := (Nat.le_mul_of_pos_left (2^k) (show 0 < 2*k+1 by omega)).trans h
  have lt : k < m := lt_of_lt_of_le Nat.lt_two_pow_self p
  exact ⟨k, Nat.le_findGreatest (by omega) f, h,
    lt_of_not_ge (Nat.findGreatest_is_greatest (P := fits) (n := m) (k := k+1)
      (show k < k+1 by omega) (by omega)),
    Nat.le_log_of_pow_le (by decide) p⟩

theorem bound {m n k r : ℕ} (p : 2^m ≤ 2*n) (hm : m < extent (k+1))
    (hk : k ≤ Nat.log 2 m) (count : r * 2^(2*k+1) = (2^m)^2) :
    r*m^2 ≤ 8*n^2*(2*Nat.log 2 m+3)^2 := by
  let d := 2*Nat.log 2 m+3
  have e : m ≤ d * (2^k*2) := by
    apply le_trans hm.le
    unfold extent d
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ r*(d * (2^k*2))^2 := Nat.mul_le_mul_left r (Nat.pow_le_pow_left e _)
    _ = (r * 2^(2*k+1)) * 2 * d^2 := by
      rw [pow_succ 2 (2*k), Nat.mul_comm 2 k, pow_mul]
      ring
    _ ≤ (2*n)^2 * 2 * d^2 := by
      rw [count]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left p 2))
    _ = _ := by unfold d; ring

variable {K X : Type}

def pad {n : ℕ} (e : Fin n ↪ (K × X)) (P : Fin n → ℝ) (r : K) (x : X) : ℝ :=
  Function.extend e P (fun _ => 0) (r,x)

theorem pad_sum [Fintype K] [Fintype X] {n : ℕ} (e : Fin n ↪ (K × X)) (P : Fin n → ℝ) :
    (∑ r, ∑ x, pad e P r x ^ 2) = ∑ i, P i ^ 2 := by
  let f := Function.extend e P (fun _ => 0)
  have t : (∑ i, P i ^ 2) = ∑ a, f a ^ 2 := by
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro a ha
      unfold f
      rw [Function.extend_apply' P _ _ ha]
      simp
    · intro i
      unfold f
      rw [e.injective.extend_apply]
  rw [t, Fintype.sum_prod_type]
  rfl

def idle [Field K] [AddCommGroup X] {k : ℕ} (M : Motion K X k) (l : ℕ) :
    Motion K (X × (Fin l → ZMod 2)) k where
  d x u := (M.d x.1 u, 0)
  w x := M.w x.1
  lin := by intros; simp [M.lin]
  inv := by intros; simp [M.inv]
  jump := by intros; simp [M.jump]

/-- Each output is a signed sum of products of entries from two zero-padded arrays.
For every n ≥ 32 the number R of outputs satisfies
R m² ≤ 8 n² (2 floor(log₂ m)+3)², where m = floor(log₂ n)+1. -/
theorem all_sizes (n : ℕ) (hn : 32 ≤ n) :
    ∃ (k : ℕ) (K X : Type) (_ : Field K) (_ : AddCommGroup X)
      (_ : Fintype K) (_ : Fintype X) (M : Motion K X k) (e : Fin n ↪ (K × X)),
      Fintype.card (X × K × X) * bitsNeeded n ^ 2 ≤
        8*n^2*(2*Nat.log 2 (bitsNeeded n)+3)^2 ∧
      ∀ P Q : Fin n → ℝ,
        (∑ x, ∑ a, ∑ b, (∑ r, term M (pad e P) (pad e Q) r x a b)^2) =
        (∑ i, P i^2) * (∑ i, Q i^2) := by
  let m := bitsNeeded n
  have m6 : 6 ≤ m :=
    Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (show 2^5 ≤ n from hn))
  have lo : n < 2^m := Nat.lt_pow_succ_log_self (by decide) n
  have hi : 2^m ≤ 2*n := by
    unfold m bitsNeeded
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨k, hk, fit, gap, log⟩ := select m m6
  let L := GaloisField 2 (2*k+1)
  let _ : Fintype L := Fintype.ofFinite _
  have q : Fintype.card L = 2^(2*k+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by omega)
  obtain ⟨Z, _, _, hz, count, ⟨D⟩⟩ := motions q (k-1) (by omega)
  let l := m - extent k
  let Y := Z × (Fin l → ZMod 2)
  have y2 (y : Y) : y+y=0 :=
    Prod.ext (hz y.1) (funext fun i => RealSquares.dup (y.2 i))
  have z : Fintype.card Y * Fintype.card L = 2^m := by
    unfold Y
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.mul_right_comm, count, q, ← pow_mul, ← pow_add]
    exact congrArg (fun a : ℕ => 2^a) (Nat.add_sub_of_le fit)
  have hle : Fintype.card (Fin n) ≤ Fintype.card (L × Y) := by
    rw [Fintype.card_fin, Fintype.card_prod, mul_comm, z]
    exact lo.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨k, L, Y, inferInstance, inferInstance, inferInstance, inferInstance, idle D l, e,
    bound hi gap log ?_, ?_⟩
  · rw [Fintype.card_prod Y (L × Y), Fintype.card_prod L Y, ← q, ← z]
    ring
  · intro P Q
    rw [identity q y2, pad_sum, pad_sum]

end TensorCuts.RealTower
