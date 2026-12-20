module

public import TensorCuts.Example
public import Mathlib.Tactic.NormNum

/-! The two-bit example, with nonzero signed residuals allowed by the
general theorem. One extra bit on the small register is sufficient. -/
@[expose] public section

namespace TensorCuts.Example
open Finset

def noise : Bool → Bool → ℤ := pair (pair 0 1) (pair 2 0)
def scale : Bool → ℤ := fun _ => 4
def radix : Bool → ℕ := fun _ => 4

theorem alias_impossible (readout : (Bool → ℤ) → Bool → ℤ) :
    ¬ Realizes radix scale (linearError radix noise)
      (fun x => registers (pair 2 8) (taps 2 1 1 1) (digit x)) readout := by
  apply impossible (m := 2) (by decide) 1 1 1 scale noise readout
  intro S hS
  by_cases h : false ∈ S
  · refine ⟨false, h, ?_⟩
    apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_) ?_
    · intro i _ _
      cases i <;> norm_num [noise, pair]
    · norm_num [Fintype.sum_bool, scale, noise, pair]
  · have ht : true ∈ S := by
      obtain ⟨j, hj⟩ := hS
      cases j
      · exact (h hj).elim
      · exact hj
    have he : S = {true} := by ext j; cases j <;> simp [h, ht]
    refine ⟨true, ht, ?_⟩
    rw [he, sum_singleton]
    norm_num [noise, scale, pair]

def repair (z : Bool → ℤ) : Bool → ℤ :=
  let y := z false
  let x := ((z true - y) % 8) / 2
  pair (4*x+y) (4*y+2*x)

theorem repaired :
    Realizes radix scale (linearError radix noise)
      (fun x => registers (pair 4 8) (taps 2 1 1 1) (digit x)) repair := by
  intro x i
  have hx : (x false).val < 4 := (x false).isLt
  have hy : (x true).val < 4 := (x true).isLt
  cases i <;>
    simp [Int.ModEq, registers, linearError, repair, scale, radix, taps, noise, pair,
      digit] <;> omega

end TensorCuts.Example

end
