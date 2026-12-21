module

public import TensorCuts.OneBit

/-!
# An arbitrary improvement when the wrap period can be halved

Halving the table changes b,q to b+1,q-1. The initial choice of
representatives is unrestricted. The multiplier times the gain is at
most twelve, independent of b.
-/

@[expose] public section

namespace TensorCuts.OneBit

open Finset TensorCuts.Weighted TensorCuts.Shortlist

variable {G : Type}

noncomputable def halve (U : Scores G) : Scores G := fun e => U e / 2

theorem halve_grid {U V : Scores G} {p : ℝ} (h : GridDifference p U V) :
    GridDifference (p/2) (halve U) (halve V) := by
  intro e
  obtain ⟨j,hj⟩ := h e
  refine ⟨j,?_⟩
  unfold halve
  rw [← sub_div,hj]
  ring

variable [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem halve_trace (U : Scores G) : trace (halve U) = trace U / 2 := by
  simp only [trace,halve,sum_div]

omit [DecidableEq G] in
theorem halve_energy (U : Scores G) : energy (halve U) = energy U / 4 := by
  simp only [energy,halve,div_pow,sum_div]
  norm_num

theorem saved_formula (U : Scores G) : saved U = 2*trace U-energy U := by
  have he := error_formula U 1
  simp only [one_mul,one_pow] at he
  unfold saved
  linarith

theorem positive_half {U : Scores G} (hpos : 0 < saved U) :
    0 < trace (halve U) ∧ diagonal (halve U) ≤ trace (halve U) ∧
    0 < energy (halve U) := by
  have he : 0 ≤ energy U := sum_nonneg fun _ _ => sq_nonneg _
  rw [saved_formula] at hpos
  have ht : 0 < trace (halve U) := by rw [halve_trace]; linarith
  have hd : diagonal (halve U) ≤ energy (halve U) := by
    rw [energy_split]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> positivity)
  have hb : energy (halve U) ≤ trace (halve U) := by rw [halve_energy, halve_trace]; linarith
  refine ⟨ht, hd.trans hb,?_⟩
  by_contra! bad
  have hz (x : G) : halve U (x,x) = 0 := by
    have h := single_le_sum (s := univ) (f := fun e => halve U e ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ (x,x))
    change _ ≤ energy (halve U) at h
    nlinarith only [h,bad]
  simp [trace,hz] at ht

variable {I A J : Type} [Fintype J] {M : J → Type} [∀ j, Fintype (M j)]

noncomputable def half_left (l : Factors M (I → A)) : Factors M (I → A) :=
  fun j m x => l j m x / 2

theorem half_raw (s : J → I → Bool) (l g : Factors M (I → A)) :
    rawTable s (half_left l) g = halve (rawTable s l g) := by
  funext e
  simp only [rawTable,raw,half_left,halve,sum_div,div_mul_eq_mul_div]

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [AddCommGroup A]

theorem wide_gain {s : J → I → Bool} {l g : Factors M (I → A)}
    {U : Scores (I → A)} {step period : ℝ}
    (grid : GridDifference step (rawTable s l g) 0)
    (wrap : GridDifference period U (rawTable s l g))
    (hpos : 0 < saved U) :
    ∃ (r k : ℕ) (f f' : Factors (fun j => Fin r × Fin k × M j) (I → A))
      (V : Scores (I → A)), (r:ℝ)*k*saved U ≤ 12 * Fintype.card (I → A) ∧
      GridDifference (step/2) (rawTable s f f') 0 ∧
      GridDifference (period/2) V (rawTable s f f') ∧
      8 * energy (fun e => V e - target e) ≤ 7 * Fintype.card (I → A) := by
  obtain ⟨ht,hd,he⟩ := positive_half hpos
  have h₁ : GridDifference (step/2) (rawTable s (half_left l) g) 0 := by
    rw [half_raw]
    have h0 : halve (0 : Scores (I → A)) = 0 := by funext e; simp [halve]
    simpa only [h0] using halve_grid grid
  have h₂ : GridDifference (period/2) (halve U) (rawTable s (half_left l) g) := by
    rw [half_raw]
    exact halve_grid wrap
  obtain ⟨r,k,f,f',V,hw,hg,hv,hl⟩ := cosine_to_lookup h₁ h₂ ht hd
  refine ⟨r,k,f,f',V,?_,hg,hv,hl⟩
  have hc : saved U * energy (halve U) ≤ trace (halve U)^2 := by
    rw [saved_formula,halve_trace,halve_energy]
    nlinarith only [sq_nonneg (trace U-energy U)]
  apply le_of_mul_le_mul_right _ he
  rw [mul_assoc ((r:ℝ)*k)]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans hw

end TensorCuts.OneBit
