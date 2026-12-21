module

public import TensorCuts.BandChannels

/-!
# Selecting one diagonal scale and budgeting its copies

A centered score on the binary grid is either zero or has magnitude
at least the reciprocal of the grid denominator. The total diagonal
magnitude is covered by b+1 bands.
-/

@[expose] public section

namespace TensorCuts.OneBit

open Finset TensorCuts.Weighted

variable {G : Type} [Fintype G]

noncomputable def absoluteTrace (U : Scores G) := ∑ x, |U (x,x)|

theorem dyadic_cover {a : ℝ} {b : ℕ} (hu : a ≤ 1) (hl : 1 ≤ 2^b*a) :
    ∃ j ∈ range (b+1), 1/2 ≤ 2^j*a ∧ 2^j*a ≤ 1 := by
  induction b generalizing a with
  | zero =>
    refine ⟨0,by simp,?_⟩
    norm_num at hl ⊢
    constructor <;> linarith
  | succ b ih =>
    by_cases h : 1/2 ≤ a
    · exact ⟨0,by simp,by simpa using h,by simpa using hu⟩
    obtain ⟨j,hj,h₁,h₂⟩ := ih (a := 2*a) (by linarith)
      (by rwa [← mul_assoc, ← pow_succ])
    refine ⟨j+1,mem_range.mpr (by have := mem_range.mp hj; omega),?_⟩
    rw [pow_succ,mul_assoc]
    exact ⟨h₁,h₂⟩

theorem choose_band (U : Scores G) (b : ℕ)
    (rangeU : ∀ x, |U (x,x)| ≤ 1)
    (grid : ∀ x, U (x,x) ≠ 0 → 1 ≤ 2^b*|U (x,x)|) :
    ∃ c : ℕ, 0 < c ∧ absoluteTrace U * c ≤ (b+1:ℝ) * (band U c).card := by
  classical
  let f (j : ℕ) := ((band U (2^j)).card:ℝ) / 2^j
  let v (x : G) (j : ℕ) := if x ∈ band U (2^j) then (1:ℝ)/2^j else 0
  have hn (x : G) (j : ℕ) : 0 ≤ v x j := by unfold v; split <;> positivity
  have hc (x : G) : |U (x,x)| ≤ ∑ j ∈ range (b+1), v x j := by
    by_cases h : U (x,x) = 0
    · rw [h,abs_zero]
      exact sum_nonneg fun j _ => hn x j
    obtain ⟨j,hj,hl,hu⟩ := dyadic_cover (rangeU x) (grid x h)
    have hm : x ∈ band U (2^j) := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_pow,Nat.cast_ofNat]
      exact ⟨hl,hu⟩
    refine le_trans ?_ (single_le_sum (fun i _ => hn x i) hj)
    simp only [v,hm,ite_true]
    exact (le_div_iff₀' (by positivity)).mpr hu
  have hs (j : ℕ) : ∑ x, v x j = f j := by
    simp only [v,f,← sum_filter,sum_const,nsmul_eq_mul]
    rw [show (univ.filter fun x => x ∈ band U (2^j)) = band U (2^j) by ext; simp]
    ring
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range (b+1)) f ⟨0,by simp⟩
  have he : absoluteTrace U ≤ (b+1:ℝ)*f j := by
    have ht := sum_le_sum (s := univ) (fun x _ => hc x)
    rw [sum_comm] at ht
    simp only [hs] at ht
    have hv := ht.trans (sum_le_sum hmax)
    simpa [absoluteTrace] using hv
  refine ⟨2^j,by positivity,?_⟩
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  unfold f at he
  rw [← mul_div_assoc] at he
  exact (le_div_iff₀ (by positivity)).mp he

theorem band_energy (U : Scores G) (c : ℕ) :
    ((band U c).card:ℝ) ≤ 4*c^2*diagonal U := by
  have hp (x : G) (hx : x ∈ band U c) : 1 ≤ 4*(c:ℝ)^2*U (x,x)^2 := by
    have hl := (mem_filter.mp hx).2.1
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hl 2
    rw [sq_abs,mul_pow] at hs
    linarith
  have he := sum_le_sum hp
  have hu := he.trans (sum_le_sum_of_subset_of_nonneg
      (subset_univ (band U c)) (fun _ _ _ => by positivity))
  simpa [diagonal,← mul_sum] using hu

end TensorCuts.OneBit
