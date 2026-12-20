module

public import TensorCuts.Shortlist

/-!
# Factoring the amplified scores on the original banks

Only the final scaled table must be integral. Both local functions in
each summand may take arbitrary real values. The new channel type at
bank j is the product of translations, checksum values and old channels.
-/

@[expose] public section

namespace TensorCuts.Shortlist

open Finset TensorCuts.Retrieval TensorCuts.Multicut

variable {I A J K : Type} {t : ℕ} [Fintype J]
variable {M : J → Type} [∀ j, Fintype (M j)]

abbrev Factors (M : J → Type) (G : Type) := (j : J) → M j → G → ℝ

noncomputable def raw (s : J → I → Bool) (l r : Factors M (I → A)) (x y : I → A) :=
  ∑ j, ∑ m, l j m (chooseSide (s j) x y) * r j m (chooseSide (s j) y x)

def Realizes (s : J → I → Bool) (l r : Factors M (I → A)) (a : Table (I → A) t) :=
  ∀ x y, ∃ z : ℤ, raw s l r x y = (z:ℝ) ∧ (z:Word t) = a x y

variable [AddCommGroup A] [Fintype I] [AddCommGroup K] [Fintype K] [DecidableEq K]

omit [Fintype I] in
theorem translated_side (s : I → Bool) (x y z : I → A) :
    chooseSide s (x+z) (y+z) = chooseSide s x y + z := by
  funext i
  cases hs : s i <;> simp [chooseSide,hs]

noncomputable def expanded (s : J → I → Bool) (l : Factors M (I → A))
    (T : Finset (I → A)) (c : T → ℝ) (h : I → A → K) :
    Factors (fun j => T × K × M j) (I → A) :=
  fun j m x => c m.1 * (if side (s j) h x = m.2.1 then (1:ℝ) else 0) *
    l j m.2.2 (x+m.1.val)

theorem expanded_raw (s : J → I → Bool) (l r : Factors M (I → A))
    (T : Finset (I → A)) (c : T → ℝ) (h : I → A → K) (x y : I → A) :
    raw s (expanded s l T c h) (expanded s r T (fun _ => 1) h) x y =
      (if check h x = check h y then (1:ℝ) else 0) *
        ∑ z : T, c z * raw s l r (x+z.val) (y+z.val) := by
  unfold raw
  simp only [Fintype.sum_prod_type]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [gate_factor (s j), sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [translated_side, translated_side]
  unfold expanded
  ring

theorem compile_shift {s : J → I → Bool} {l r : Factors M (I → A)}
    {a : Table (I → A) t} (ha : Realizes s l r a)
    (T : Finset (I → A)) (c : T → Word t) (h : I → A → K) :
    Realizes s (expanded s l T (fun z => (c z).val) h) (expanded s r T (fun _ => 1) h)
      (filterScore (shifted a T c) h) := by
  intro x y
  rw [expanded_raw]
  by_cases he : check h x = check h y
  · have hw (i : T) := ha (x+i.val) (y+i.val)
    choose f hf hg using hw
    refine ⟨∑ i, ((c i).val:ℤ) * f i,?_,?_⟩
    · simp only [he, ite_true, one_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hf]
    · simp only [filterScore, he, ite_true, shifted, mix, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast, ZMod.natCast_zmod_val, hg]
  · exact ⟨0,by simp [he],by simp [filterScore,he]⟩

variable [DecidableEq I] [Fintype A] [DecidableEq A]

theorem amplify (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K]
    {s : J → I → Bool} {l r : Factors M (I → A)}
    {a : Table (I → A) t} (ha : Realizes s l r a) {n : ℕ}
    (hn : Fintype.card (I → A) ≤ n * (hits a).card)
    (hk : 32 * n * (wrong a).card ≤ Fintype.card K * Fintype.card (I → A)) :
    ∃ (T : Finset (I → A)) (f g : Factors (fun j => T × K × M j) (I → A))
      (b : Table (I → A) t),
      (∀ j, Fintype.card (T × K × M j) ≤ n * Fintype.card K * Fintype.card (M j)) ∧
      Realizes s f g b ∧
      8 * (diagLoss b + offLoss b) ≤ 7 * (Fintype.card (I → A) * scale t ^ 2) := by
  obtain ⟨T,c,h,ht,hb⟩ := shortlist_reduction K a hn hk
  refine ⟨T,_,_,_,?_, compile_shift ha T c h,hb⟩
  intro j
  simp only [Fintype.card_prod, Fintype.card_coe, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ht

theorem round_budget {N H W : ℕ} (hh : 0 < H) (hb : H ≤ N) :
    ∃ n k : ℕ, 0 < k ∧ N ≤ n*H ∧ 32*n*W ≤ k*N ∧ n*k*H^2 ≤ 128*N*(H+W) := by
  let n := N/H + 1
  let k := 32*n*W/N + 1
  have hp : 0 < N := hh.trans_le hb
  have hn : N ≤ n*H := by
    unfold n
    rw [Nat.succ_mul, Nat.mul_comm (N/H)]
    have hm := Nat.mod_add_div N H
    have ht := Nat.mod_lt N hh
    omega
  have hu : n*H ≤ 2*N := by
    unfold n
    rw [Nat.succ_mul, Nat.mul_comm (N/H)]
    have h := Nat.mul_div_le N H
    omega
  have hk : 32*n*W ≤ k*N := by
    unfold k
    rw [Nat.succ_mul (32*n*W/N) N, Nat.mul_comm (_/N)]
    have hm := Nat.mod_add_div (32*n*W) N
    have ht := Nat.mod_lt (32*n*W) hp
    omega
  have hv : k*N ≤ 32*n*W+N := by
    unfold k
    rw [Nat.succ_mul (32*n*W/N) N, Nat.mul_comm (_/N)]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  refine ⟨n,k, Nat.succ_pos _, hn,hk,?_⟩
  apply le_of_mul_le_mul_right _ hp
  have h1 := Nat.mul_le_mul_left (n*H^2) hv
  have h2 := Nat.mul_le_mul_right (32*W) (Nat.pow_le_pow_left hu 2)
  have h3 := Nat.mul_le_mul_right (H*N) hu
  linarith only [h1,h2,h3,Nat.zero_le (N^2*H),Nat.zero_le (N^2*W)]

/-- Full finite compilation. The ratio bound is written without division,
so that all counting and loss comparisons take place in the naturals. -/
theorem list_to_lookup {s : J → I → Bool} {l r : Factors M (I → A)}
    {a : Table (I → A) t} (ha : Realizes s l r a) (hh : 0 < (hits a).card) :
    ∃ (k : ℕ) (T : Finset (I → A))
      (f g : Factors (fun j => T × Fin k × M j) (I → A)) (b : Table (I → A) t),
      T.card * k * (hits a).card ^ 2 ≤
        128 * Fintype.card (I → A) * ((hits a).card + (wrong a).card) ∧
      Realizes s f g b ∧
      8 * (diagLoss b + offLoss b) ≤ 7 * (Fintype.card (I → A) * scale t ^ 2) := by
  obtain ⟨n,k,hk,hn,hw,hb⟩ := round_budget (W := (wrong a).card) hh
    (card_le_univ (hits a))
  let _ : NeZero k := ⟨hk.ne'⟩
  have ht : 32 * n * (wrong a).card ≤ Fintype.card (Fin k) * Fintype.card (I → A) :=
    by simpa using hw
  obtain ⟨T,c,h,hs,hb'⟩ := shortlist_reduction (Fin k) a hn ht
  refine ⟨k,T,_,_,_,?_,compile_shift ha T c h,hb'⟩
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k hs)).trans hb

end TensorCuts.Shortlist
