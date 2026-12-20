module

public import TensorCuts.Threshold
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Evaluating the cut for words

A logical shift of d crosses the threshold pair (i,j) on exactly
the destination positions in [i-d, min(j,B-d)), with truncation at
zero. A full output word contributes B-i at threshold i.
-/

@[expose] public section

namespace TensorCuts.Routing

open Finset

private theorem range_count (n a b : ℕ) :
    (List.range n).countP (fun k => decide (a ≤ k ∧ k < b)) = min n b - a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_cons]
    simp only [List.countP_nil, zero_add, decide_eq_true_eq]
    split <;> omega

theorem shift_ok (B d : ℕ) : ∀ w ∈ shift B d, w.src ≤ B := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  have := List.mem_range.mp hi
  dsimp
  omega

theorem store_ok (B m : ℕ) : ∀ w ∈ storeWords B m, w.src ≤ B := by
  intro w hw
  obtain ⟨l, hl, mem⟩ := List.mem_flatten.mp hw
  rw [(List.mem_replicate.mp hl).2] at mem
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  exact List.mem_range.mp hi

def toll (B d i j : ℕ) := min (B-d) j - (i-d)

theorem shift_cross (B d i j : ℕ) : crossing (shift B d) i j = toll B d i j := by
  unfold crossing shift toll
  rw [List.countP_map, ← range_count]
  congr 1
  funext k
  simp only [Function.comp_apply, decide_eq_decide]
  omega

theorem store_cross (B m i : ℕ) : crossing (storeWords B m) i 0 = m*(B-i) := by
  induction m with
  | zero => simp [crossing, storeWords]
  | succ m ih =>
    let b := (List.range B).map fun k => Wire.mk (k+1) 0
    have one : crossing b i 0 = B-i := by
      have r := range_count B i B
      rw [min_self] at r
      unfold crossing b
      rw [List.countP_map, ← r]
      apply List.countP_congr
      intro k hk
      have := List.mem_range.mp hk
      simp only [Function.comp_apply, decide_eq_true_eq]
      omega
    have rep : storeWords B (m+1) = b ++ storeWords B m := by
      simp [storeWords, b, List.replicate_succ]
    rw [rep, Nat.succ_mul, Nat.add_comm, ← ih, ← one]
    exact List.countP_append

def gain (B t d : ℕ) := min (min t (B-t)) (min d (B-d))

theorem static_toll (l t d : ℕ) : toll (l+t) d l l = gain (l+t) t d := by
  unfold toll gain
  omega


theorem field_count (l n t i : ℕ) :
    profile (fields l n t) i = n * min t (i-l) := by
  have eq : ((range t).filter fun k => l + k + 1 ≤ i) = range (min t (i-l)) := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  have one : (∑ a : Fin t, if l + a.val + 1 ≤ i then 1 else 0) = min t (i-l) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if l + k + 1 ≤ i then 1 else 0)]
    rw [← card_filter, eq, card_range]
  unfold profile fields
  rw [card_filter, Fintype.sum_prod_type]
  simp only [one, sum_const, card_fin, nsmul_eq_mul, Nat.cast_id]

theorem profile_mono {I : Type} [Fintype I] (p : I → ℕ) : Monotone (profile p) := by
  intro i j ij
  exact card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans ij⟩

def scan (B : ℕ) (ds : List ℕ) (v : ℕ → ℕ) :=
  (ds.map (shift B)).flatten.foldl step v

theorem scan_cons (B d : ℕ) (ds : List ℕ) (v : ℕ → ℕ) :
    scan B (d :: ds) v = scan B ds ((shift B d).foldl step v) := by
  simp [scan, List.foldl_append]

theorem scan_upper (B : ℕ) (ds : List ℕ) {v : ℕ → ℕ} (mono : Monotone v) (h : ℕ) :
    scan B ds v h ≤ v h + (ds.map (fun d => toll B d h h)).sum := by
  induction ds generalizing v with
  | nil => exact le_rfl
  | cons d ds ih =>
    have one := block_upper mono (ordered_shift B d) (le_refl h)
    rw [shift_cross] at one
    rw [scan_cons, List.map_cons, List.sum_cons]
    exact (ih (fold_mono mono (shift B d))).trans (by omega)

def retained (l t n m : ℕ) (ds : List ℕ) :=
  capacity (fields l n t) (pack (l+t) m ds) 0

theorem read_last (l t n m : ℕ) (ds : List ℕ) :
    retained l t n m ds = (storeWords (l+t) m).foldl step
      (scan (l+t) ds (profile (fields l n t))) 0 := by
  simp [retained, capacity, pack, scan, List.foldl_append]

theorem static_bound (l t n m : ℕ) (ds : List ℕ) (i : ℕ) :
    retained l t n m ds ≤
      n * min t (i-l) + (ds.map (fun d => toll (l+t) d i i)).sum + m * (l+t-i) := by
  rw [read_last]
  have mono : Monotone (scan (l+t) ds (profile (fields l n t))) :=
    fold_mono (profile_mono _) _
  have store := block_upper mono (ordered_store (l+t) m) (Nat.zero_le i)
  rw [store_cross] at store
  have shifts := scan_upper (l+t) ds (profile_mono (fields l n t)) i
  rw [field_count] at shifts
  exact store.trans (Nat.add_le_add_right shifts _)


def budget (l t n m : ℕ) (ds : List ℕ) :=
  min (min (n*t) (m*(l+t))) (m*t + (ds.map (gain (l+t) t)).sum)

theorem retained_upper (l t n m : ℕ) (ds : List ℕ) :
    retained l t n m ds ≤ budget l t n m ds := by
  have no (B d : ℕ) : toll B d B B = 0 := by unfold toll; omega
  have zero (B d : ℕ) : toll B d 0 0 = 0 := by unfold toll; omega
  have a := static_bound l t n m ds (l+t)
  have b := static_bound l t n m ds 0
  have c := static_bound l t n m ds l
  simp [no] at a
  simp [zero] at b
  simp [static_toll, Nat.add_comm] at c
  exact le_min (le_min a b) c

end TensorCuts.Routing

end
