module

public import TensorCuts.Separation
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A cut through integer multiply-accumulate registers. Restrict each source
to its own arithmetic progression before counting visible register values. -/
@[expose] public section

namespace TensorCuts
open Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Register k accumulates signed integer products and wraps modulo L k. -/
def registers (L : κ → ℤ) (C : κ → ι → ℤ) (x : ι → ℤ) (k : κ) : ℤ :=
  (∑ j, C k j * x j) % L k

def restrictBox {Q q : ι → ℕ} (s : ι → ℕ) (hs : ∀ i, 0 < s i) (size : ∀ i, s i * q i = Q i)
    (x : Box q) : Box Q := fun i => ⟨s i * (x i).val, by
  rw [← size]
  exact Nat.mul_lt_mul_of_pos_left (x i).isLt (hs i)⟩

/-- A direct encoding of the reduced residues. -/
def reduced {q : ι → ℕ} (w : κ → ℕ) (pos : ∀ k, 0 < w k)
    (B : κ → ι → ℤ) (x : Box q) : Box w := fun k =>
  let z := registers (fun k => (w k : ℤ)) B (digit x) k
  ⟨z.toNat, by
    have hp := pos k
    have h : z < (w k : ℤ) := Int.emod_lt_of_pos _ (by change 0 < (w k : ℤ); omega)
    omega⟩

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
theorem reduced_value {q : ι → ℕ} (w : κ → ℕ) (pos : ∀ k, 0 < w k)
    (B : κ → ι → ℤ) (x : Box q) (k : κ) :
    digit (reduced w pos B x) k = registers (fun k => (w k : ℤ)) B (digit x) k := by
  unfold reduced digit
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by change (w k : ℤ) ≠ 0; have := pos k; omega))

/-- q is the number of retained digits and s their stride. For each register
factor out an arbitrary common divisor of its period and all strided taps.
The decoder need not be linear, continuous, or computationally efficient. -/
theorem strided_capacity
    {Q q s : ι → ℕ} {D : ι → ℤ} {E : ι → ι → ℤ}
    {C B : κ → ι → ℤ} {L g : κ → ℤ} {w : κ → ℕ}
    {readout : (κ → ℤ) → ι → ℤ}
    (valid : Realizes Q D (linearError Q E) (fun x => registers L C (digit x)) readout)
    (hs : ∀ i, 0 < s i) (size : ∀ i, s i * q i = Q i)
    (hg : ∀ k, 0 < g k) (period : ∀ k, L k = g k * (w k : ℤ)) (pos : ∀ k, 0 < w k)
    (taps : ∀ k j, 1 < q j → C k j * (s j : ℤ) = g k * B k j)
    (rows : RowTest q (fun i => D i * (s i : ℤ)) (fun i j => E i j * (s j : ℤ))) :
    (∏ i, q i) ≤ ∏ k, w k := by
  let dec (z : Box w) := readout (fun k => g k * digit z k)
  refine capacity (enc := reduced w pos B) (readout := dec) ?_ (peels_of_rows rows)
  intro x i
  let y := restrictBox s hs size x
  have hy (j : ι) : digit y j = (s j : ℤ) * digit x j := by
    simp only [y, restrictBox, digit, Nat.cast_mul]
  have hr : registers L C (digit y) = (fun k => g k * digit (reduced w pos B x) k) := by
    funext k
    rw [reduced_value]
    unfold registers
    rw [period, ← Int.mul_emod_mul_of_pos _ _ (hg k), mul_sum]
    congr 1
    refine sum_congr rfl ?_
    intro j _
    by_cases h : 1 < q j
    · rw [hy, ← mul_assoc, taps k j h, mul_assoc]
    · have hx : digit x j = 0 := by unfold digit; omega
      rw [hy, hx, mul_zero, mul_zero, mul_zero, mul_zero]
  have h := valid y i
  dsimp only at h
  rw [hr, hy, ← mul_assoc] at h
  have hp : D i * (Q i : ℤ) = D i * (s i : ℤ) * q i := by
    rw [← size, Nat.cast_mul, mul_assoc]
  have he : linearError Q E y i = linearError q (fun a b => E a b * (s b : ℤ)) x i := by
    unfold linearError
    simp_rw [hy, ← mul_assoc]
  rw [hp, he] at h
  exact h

end TensorCuts

end
