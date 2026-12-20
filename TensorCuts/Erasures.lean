module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

/-!
# Deterministic completion of binary erasures

A letter is erased with probability 1/2. Each visible bit has
probability 1/4. Integer weights clear the denominator 4^n.
Time runs from the tail to the head: index zero is the newest
letter in each prefix. No auxiliary random symbols are supplied.
-/

@[expose] public section

namespace TensorCuts.Completion

open Finset

abbrev Input (n : ℕ) := Fin n → Option Bool
abbrev Output (n : ℕ) := Fin n → Bool
abbrev Rule (n : ℕ) := Input n → Output n

variable {n : ℕ}

def cost : Option Bool → ℕ
  | none => 2
  | some _ => 1

def weight (x : Input n) : ℕ := ∏ i, cost (x i)

def maskFree (y : Output n) : Input n := fun i => some (y i)

/-- Every non-erased bit must be kept. -/
def Valid (f : Rule n) : Prop := ∀ x i b, x i = some b → f x i = b

def load (f : Rule n) (y : Output n) : ℕ :=
  ∑ x, if f x = y then weight x else 0

theorem weight_sum (n : ℕ) : ∑ x : Input n, weight x = 4^n := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Option Bool) (fun _ b => cost b)]
  simp [Fintype.sum_option, cost]

theorem load_sum (f : Rule n) : ∑ y, load f y = 4^n := by
  unfold load
  rw [sum_comm]
  simp [weight_sum]

theorem weight_extend (b : Option Bool) (x : Input n) :
    weight (n := n+1) (Fin.cons b x) = cost b * weight x := by
  simp [weight, Fin.prod_univ_succ]

theorem visible (f : Rule n) (ok : Valid f) (y : Output n) : f (maskFree y) = y :=
  funext fun i => ok _ i _ rfl

theorem odd_load (f : Rule n) (ok : Valid f) (y : Output n) :
    load f y % 2 = 1 := by
  have row (x : Input n) :
      (if f x = y then weight x else 0) % 2 = if x = maskFree y then 1 else 0 := by
    by_cases h : x = maskFree y
    · subst x
      simp [visible f ok, weight, maskFree, cost]
    rw [ite_eq_right h]
    split
    next e =>
      have erased : ∃ i, x i = none := by
        by_contra! all
        apply h
        funext i
        cases eq : x i with
        | none => exact (all i eq).elim
        | some b =>
          have := ok x i b eq
          rw [e] at this
          simp [maskFree, this]
      obtain ⟨i, hi⟩ := erased
      have dvd := dvd_prod_of_mem (fun j => cost (x j)) (mem_univ i)
      rw [hi] at dvd
      exact Nat.mod_eq_zero_of_dvd dvd
    next => rfl
  rw [load, sum_nat_mod]
  simp_rw [row]
  simp

/-- An online family of rules, with every old output irrevocable. -/
structure Causal (f : ∀ k, Rule k) : Prop where
  valid : ∀ k, Valid (f k)
  fixed : ∀ k (x : Input (k+1)), Fin.tail (f (k+1) x) = f k (Fin.tail x)

theorem split_words {X M : Type} [Fintype X] [AddCommMonoid M]
    (f : (Fin (n+1) → X) → M) :
    ∑ x, f x = ∑ (b : X), ∑ x : Fin n → X, f (Fin.cons b x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => X)) f, Fintype.sum_prod_type]
  rfl

theorem split_outputs {M : Type} [AddCommMonoid M] (f : Output (n+1) → M) :
    ∑ z, f z = ∑ y : Output n, (f (Fin.cons false y) + f (Fin.cons true y)) := by
  rw [split_words, Fintype.sum_bool, sum_add_distrib, add_comm]


theorem child_sum {f : ∀ k, Rule k} (online : Causal f) (y : Output n) :
    load (f (n+1)) (Fin.cons false y) + load (f (n+1)) (Fin.cons true y) =
      4 * load (f n) y := by
  have pair (x : Input (n+1)) :
      (if f (n+1) x = Fin.cons false y then weight x else 0) +
      (if f (n+1) x = Fin.cons true y then weight x else 0) =
      (if f n (Fin.tail x) = y then weight x else 0) := by
    rw [← online.fixed]
    generalize f (n+1) x = z
    have em : z = Fin.cons (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
    conv_lhs =>
      rw [em]
    simp only [Fin.cons_inj]
    cases z 0 <;> simp
  unfold load
  rw [← sum_add_distrib]
  simp_rw [pair]
  rw [split_words, Fintype.sum_option, Fintype.sum_bool, ← sum_add_distrib,
    ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [Fin.tail_cons, weight_extend, cost]
  split <;> omega

end TensorCuts.Completion

end
