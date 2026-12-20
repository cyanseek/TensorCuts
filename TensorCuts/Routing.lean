module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Pairwise

/-!
# Finite capacity of ordered word operations

An input is a family of independent symbols. Level h can inspect all
wires at levels ≤ h. A block moves one symbol per wire, computed from
the state BEFORE that block. Level zero is reserved for the reader.
The program may use nonlinear functions of all accessible symbols.
-/

@[expose] public section

namespace TensorCuts.Routing

open Finset

/-- A position in a single word operation. -/
structure Wire where
  src : ℕ
  dst : ℕ
  deriving DecidableEq, Repr

/-- Agreement on all data accessible at each level. -/
@[ext] structure View (X : Type) where
  low : ℕ → X → X → Prop
  down : ∀ {h k x y}, h ≤ k → low k x y → low h x y

variable {X I A : Type}

/-- The new and old wires can both be read at and above the destination. -/
def View.add (V : View X) (d : ℕ) (f : X → A) : View X where
  low := fun h x y => V.low h x y ∧ (d ≤ h → f x = f y)
  down := fun h xy => ⟨V.down h xy.1, fun hd => xy.2 (hd.trans h)⟩

def sees (V : View X) (h : ℕ) (f : X → A) : Prop :=
  ∀ x y, V.low h x y → f x = f y

/-- All coordinates in a block use the same frozen input view R. -/
inductive Block (A : Type) (R : View X) : List Wire → View X → View X → Prop
  | nil (V) : Block A R [] V V
  | cons {w ws V W} (f : X → A) (legal : sees R w.src f)
      (rest : Block A R ws (V.add w.dst f) W) : Block A R (w :: ws) V W

/-- Successive applications may access earlier blocks. -/
inductive Runs (A : Type) : List (List Wire) → View X → View X → Prop
  | nil (V) : Runs A [] V V
  | cons {b bs V W Z} (first : Block A V b V W) (rest : Runs A bs W Z) :
      Runs A (b :: bs) V Z

/-- For simultaneous wires sort by destination. This changes no read. -/
def Ordered (b : List Wire) : Prop := b.Pairwise (fun a c => a.dst ≤ c.dst)

def initial (A : Type) (p : I → ℕ) : View (I → A) where
  low := fun h x y => ∀ i, p i ≤ h → x i = y i
  down := fun h xy i hi => xy i (hi.trans h)

def step (v : ℕ → ℕ) (w : Wire) (h : ℕ) : ℕ :=
  if w.dst ≤ h ∧ h < w.src then min (v h + 1) (v w.src) else v h

def profile [Fintype I] (p : I → ℕ) (h : ℕ) :=
  #{i | p i ≤ h}

def capacity [Fintype I] (p : I → ℕ) (schedule : List (List Wire)) (h : ℕ) :=
  schedule.flatten.foldl step (profile p) h

/-- The code may differ at every height. -/
def Bounded (A : Type) [Fintype A] (V : View X) (v : ℕ → ℕ) : Prop :=
  ∀ h, ∃ (T : Type) (_ : Fintype T) (encode : X → T),
    Fintype.card T ≤ Fintype.card A ^ v h ∧ ∀ x y, encode x = encode y → V.low h x y

theorem initial_bound [Fintype I] [Fintype A] (p : I → ℕ) :
    Bounded A (initial A p) (profile p) := by
  classical
  intro h
  let S := Finset.univ.filter fun i => p i ≤ h
  refine ⟨S → A, inferInstance, fun x i => x i, ?_, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_coe]
    exact le_rfl
  · intro x y e i hi
    exact congrFun e (⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩ : S)


theorem step_bound [Fintype A] {V : View X} {v : ℕ → ℕ} (bd : Bounded A V v)
    (w : Wire) {f : X → A} (legal : sees V w.src f) :
    Bounded A (V.add w.dst f) (step v w) := by
  intro h
  obtain ⟨T, iT, enc, size, property⟩ := bd h
  by_cases a : w.dst ≤ h ∧ h < w.src
  · rw [step, ite_eq_left a]
    by_cases small : v h + 1 ≤ v w.src
    · rw [min_eq_left small]
      refine ⟨T × A, inferInstance, fun x => (enc x, f x), ?_, ?_⟩
      · rw [Fintype.card_prod, pow_succ]
        exact Nat.mul_le_mul_right _ size
      · intro x y e
        exact ⟨property x y (congrArg Prod.fst e), fun _ => congrArg Prod.snd e⟩
    · rw [min_eq_right (lt_of_not_ge small).le]
      obtain ⟨D, iD, code, bound, agree⟩ := bd w.src
      refine ⟨D, iD, code, bound, fun x y e => ?_⟩
      exact ⟨V.down a.2.le (agree x y e), fun _ => legal x y (agree x y e)⟩
  · rw [step, ite_eq_right a]
    refine ⟨T, iT, enc, size, fun x y e => ⟨property x y e, fun hd => ?_⟩⟩
    exact legal x y (V.down (by omega) (property x y e))

theorem block_bound [Fintype A] {R V W : View X} {b : List Wire} {v : ℕ → ℕ}
    (block : Block A R b V W) (bd : Bounded A V v)
    (old : ∀ h x y, V.low h x y → R.low h x y) :
    Bounded A W (b.foldl step v) := by
  induction block generalizing v with
  | nil => exact bd
  | @cons w ws V W f legal _ ih =>
    exact ih (step_bound bd w (f := f) (fun x y e => legal x y (old _ _ _ e)))
      (fun h x y e => old h x y e.1)

theorem runs_bound [Fintype A] {V W : View X} {bs : List (List Wire)} {v : ℕ → ℕ}
    (program : Runs A bs V W) (bd : Bounded A V v) :
    Bounded A W (bs.flatten.foldl step v) := by
  induction program generalizing v with
  | nil => exact bd
  | cons first _ ih =>
    rw [List.flatten_cons, List.foldl_append]
    exact ih (block_bound first bd (fun _ _ _ e => e))


/-- Number of completely correct tables on the uniform input space. -/
def hits [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (read : (I → A) → I → A) := #{x | read x = x}

/-- Arbitrarily complex reads cannot exceed the prefix bound. -/
theorem success_le [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {p : I → ℕ} {bs : List (List Wire)} {V : View (I → A)}
    (program : Runs A bs (initial A p) V) {h : ℕ} {read : (I → A) → I → A}
    (decoder : sees V h read) :
    hits read ≤ Fintype.card A ^ capacity p bs h := by
  obtain ⟨T, iT, code, size, agree⟩ := runs_bound program (initial_bound p) h
  let S := univ.filter fun x => read x = x
  have inj : Function.Injective (fun x : S => code x.val) := by
    intro x y e
    apply Subtype.ext
    exact (mem_filter.mp x.property).2.symm.trans
      ((decoder _ _ (agree _ _ e)).trans (mem_filter.mp y.property).2)
  have b := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe] at b
  exact b.trans size

end TensorCuts.Routing

end
