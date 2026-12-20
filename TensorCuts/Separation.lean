module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Ring.Abs

/-! A finite two-error cut bound. Digit alphabets, output scales, and
channel sizes may all vary. No rank assumption or asymptotic limit. -/

@[expose] public section

namespace TensorCuts
open Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- One integer digit per coordinate. -/
abbrev Box (q : ι → ℕ) := (i : ι) → Fin (q i)

def digit {q : ι → ℕ} (x : Box q) (i : ι) : ℤ := (x i).val

/-- Wraparound by whole register periods is harmless. The second error is
measured by its oscillation, so even a large constant bias is allowed. -/
def Realizes {α : Type} (q : ι → ℕ) (D : ι → ℤ) (err : Box q → ι → ℤ)
    (enc : Box q → α) (readout : α → ι → ℤ) : Prop :=
  ∀ x i, readout (enc x) i ≡ D i * digit x i + err x i [ZMOD D i * (q i : ℤ)]

/-- Every nonempty set of potentially changed coordinates has an output
whose error varies by strictly less than one digit step on this fiber. -/
def Peels (q : ι → ℕ) (D : ι → ℤ) (err : Box q → ι → ℤ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → ∃ i ∈ S, ∀ x y : Box q,
    (∀ j ∉ S, x j = y j) → |err x i - err y i| < D i

theorem separate_digit {q : ℕ} (x y : Fin q) (d u v : ℤ)
    (small : |u - v| < d)
    (same : d * (x.val : ℤ) + u ≡ d * (y.val : ℤ) + v [ZMOD d * (q : ℤ)]) :
    x = y := by
  have hd : 0 < d := lt_of_le_of_lt (abs_nonneg _) small
  obtain ⟨k, hk⟩ := same.dvd
  have h : u - v = d * ((y.val : ℤ) - x.val - (q : ℤ) * k) := by
    linarith only [hk]
  have hdiv : d ∣ u - v := ⟨_, h⟩
  have hz : u - v = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
    rw [abs_lt] at small
    omega
  rw [hz] at h
  have hc := (mul_eq_zero.mp h.symm).resolve_left hd.ne'
  have hq : (q : ℤ) ∣ (y.val : ℤ) - x.val := ⟨k, by omega⟩
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hq (by omega)
  exact Fin.ext (by omega)

omit [DecidableEq ι] in
theorem injective_of_peels {α : Type} {q : ι → ℕ} {D : ι → ℤ}
    {err : Box q → ι → ℤ} {enc : Box q → α} {readout : α → ι → ℤ}
    (valid : Realizes q D err enc readout) (peel : Peels q D err) :
    Function.Injective enc := by
  intro x y hxy
  by_contra h
  let S := univ.filter fun i => x i ≠ y i
  have nonempty : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, osc⟩ := peel S nonempty
  have small := osc x y (by
    intro j hj
    by_contra hne
    exact hj (mem_filter.mpr ⟨mem_univ _, hne⟩))
  have ax := valid x i
  rw [hxy] at ax
  exact (mem_filter.mp hi).2 (separate_digit (x i) (y i) _ _ _ small
    (ax.symm.trans (valid y i)))

theorem capacity {q : ι → ℕ} {w : κ → ℕ} {D : ι → ℤ}
    {err : Box q → ι → ℤ} {enc : Box q → Box w} {readout : Box w → ι → ℤ}
    (valid : Realizes q D err enc readout) (peel : Peels q D err) :
    (∏ i, q i) ≤ ∏ k, w k := by
  simpa only [Box, Fintype.card_pi, Fintype.card_fin] using
    Fintype.card_le_of_injective enc (injective_of_peels valid peel)

/-- The error of an integer matrix after subtracting the intended diagonal
and discarding arbitrary multiples of the output periods. -/
def linearError (q : ι → ℕ) (E : ι → ι → ℤ) (x : Box q) (i : ι) : ℤ :=
  ∑ j, E i j * digit x j

def RowTest (q : ι → ℕ) (D : ι → ℤ) (E : ι → ι → ℤ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → ∃ i ∈ S,
    ∑ j ∈ S, |E i j| * ((q j : ℤ) - 1) < D i

omit [DecidableEq ι] in
theorem peels_of_rows {q : ι → ℕ} {D : ι → ℤ} {E : ι → ι → ℤ}
    (rows : RowTest q D E) : Peels q D (linearError q E) := by
  intro S hS
  obtain ⟨i, hi, bound⟩ := rows S hS
  refine ⟨i, hi, ?_⟩
  intro x y outside
  unfold linearError
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [← sum_subset (subset_univ S) (by
    intro j _ hj
    simp [digit, outside j hj])]
  refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) bound
  intro j _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold digit
  rw [abs_le]
  constructor <;> omega

end TensorCuts

end
