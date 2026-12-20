module

public import TensorCuts.Erasures

/-!
# One-bit feedback and a cyclic completion

At an erasure, write the previous erasure flag. The cyclic version
starts with the final flag. Reversing the word makes the latter a
one-step lookahead rule with just the first flag retained to wrap.
-/

@[expose] public section

namespace TensorCuts.Completion

open Finset

variable {n : ℕ}

def flag (c : Bool) : ∀ n, Input n → Bool
  | 0, _ => c
  | _+1, x => (x 0).isNone

def lag (c : Bool) : ∀ n, Rule n
  | 0, _ => Fin.elim0
  | n+1, x =>
    Fin.cons ((x 0).getD (flag c n (Fin.tail x))) (lag c n (Fin.tail x))

theorem lag_valid (c : Bool) (n : ℕ) : Valid (lag c n) := by
  induction n with
  | zero => exact fun _ i => Fin.elim0 i
  | succ n ih =>
    intro x i
    refine Fin.cases ?_ ?_ i
    · intro b e
      simp [lag, e]
    · intro j b e
      simpa only [lag, Fin.cons_succ] using ih (Fin.tail x) j b e

theorem lag_causal (c : Bool) : Causal (lag c) := by
  exact ⟨lag_valid c, fun k x => by simp [lag]⟩

def closed (n : ℕ) (x : Input n) := lag (flag false n x) n x

theorem closed_valid (n : ℕ) : Valid (closed n) :=
  fun x => lag_valid (flag false n x) n x

/-- Joint mass at an output word and ending flag. -/
def part (c : Bool) (y : Output n) (s : Bool) :=
  ∑ x, if lag c n x = y ∧ flag c n x = s then weight x else 0

theorem part_zero (c s : Bool) (y : Output 0) :
    part c y s = if c = s then 1 else 0 := by
  have h (x : Input 0) : lag c 0 x = y := Subsingleton.elim _ _
  simp [part, h, weight, flag]

theorem part_total (c : Bool) (y : Output n) :
    part c y false + part c y true = load (lag c n) y := by
  unfold part load
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases flag c n x <;> simp

theorem part_visible (c b : Bool) (y : Output n) :
    part c (n := n+1) (Fin.cons b y) false = load (lag c n) y := by
  unfold part load
  rw [split_words, Fintype.sum_option, Fintype.sum_bool]
  cases b <;> simp [lag, flag, weight_extend, cost, Fin.cons_inj]

theorem part_erased (c b : Bool) (y : Output n) :
    part c (n := n+1) (Fin.cons b y) true = 2 * part c y b := by
  unfold part
  rw [split_words, Fintype.sum_option, Fintype.sum_bool, mul_sum]
  simp [lag, flag, weight_extend, cost, Fin.cons_inj, and_comm]
  have dist (p : Prop) [Decidable p] (u : ℕ) :
      (if p then 2*u else 0) = 2*(if p then u else 0) := by split_ifs <;> simp
  exact sum_congr rfl (fun _ _ => dist _ _)


theorem part_gap (c : Bool) (y : Output n) :
    part c y false + 1 = part c y true ∨ part c y true + 1 = part c y false := by
  induction n with
  | zero => cases c <;> simp [part_zero]
  | succ n ih =>
    let z := Fin.tail y
    obtain ⟨b, e⟩ : ∃ b, y = Fin.cons b z := ⟨y 0, (Fin.cons_self_tail _).symm⟩
    rw [e, part_visible, part_erased, ← part_total]
    have := ih z
    cases b <;> omega

/-- Each parent splits into 2k-1 and 2k+1, in some order. -/
theorem nearest (c : Bool) (y : Output n) :
    let L := load (lag c n) y
    let U := load (lag c (n+1)) (Fin.cons false y)
    let V := load (lag c (n+1)) (Fin.cons true y)
    (U+1 = 2*L ∧ V = 2*L+1) ∨ (V+1 = 2*L ∧ U = 2*L+1) := by
  dsimp only
  simp only [← part_total, part_visible, part_erased]
  have a := part_total c y
  have b := part_gap c y
  omega

theorem column (y : Output n) (s : Bool) : part false y s + part true y s = 2^n := by
  induction n generalizing s with
  | zero => cases s <;> simp [part_zero]
  | succ n ih =>
    let z := Fin.tail y
    obtain ⟨b, e⟩ : ∃ b, y = Fin.cons b z := ⟨y 0, (Fin.cons_self_tail _).symm⟩
    rw [e, pow_succ]
    cases s
    · rw [part_visible, part_visible, ← part_total, ← part_total]
      have := ih z false
      have := ih z true
      omega
    · rw [part_erased, part_erased]
      have := ih z b
      omega

theorem trace_load (y : Output (n+1)) :
    load (closed (n+1)) y = part false y false + part true y true := by
  unfold load part
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases h : (x 0).isNone <;> simp [closed, flag, h]

/-- Every cyclic output has mass exactly one integer unit from the mean. -/
theorem uniform_gap (y : Output (n+1)) :
    load (closed (n+1)) y + 1 = 2^(n+1) ∨
      load (closed (n+1)) y = 2^(n+1) + 1 := by
  rw [trace_load]
  have := column y false
  have := part_gap true y
  omega

end TensorCuts.Completion

end
