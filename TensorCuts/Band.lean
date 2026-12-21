module

public import TensorCuts.OneMean

/-!
# A dyadic band on the diagonal

If H of the N diagonal positions reach absolute magnitude in [1/2,1]
after integer multiplication, at most r shifts with r H ≥ N suffice.
The gate size is governed by squared off-diagonal energy.
-/

@[expose] public section

namespace TensorCuts.OneBit

open Finset TensorCuts.Weighted TensorCuts.Shortlist

variable {G I A K : Type}

noncomputable def band [Fintype G] (U : Scores G) (c : ℕ) :=
  univ.filter fun x => 1/2 ≤ |c * U (x,x)| ∧ |c * U (x,x)| ≤ 1

noncomputable def copies [AddCommGroup G] (U : Scores G) (c : ℕ) (T : Finset G)
    (j : T) : Scores G := fun e => c * U (e.1+j.val,e.2+j.val)

theorem shifted_off [Fintype G] [DecidableEq G] [AddCommGroup G]
    (U : Scores G) (c : ℕ) (T : Finset G) (j : T) :
    off (copies U c T j) = (c:ℝ)^2*off U := by
  unfold off
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (j.val,j.val)) _ _ fun e => ?_
  change _ = _ * (if e.1+j.val = e.2+j.val then 0 else U (e.1+j.val,e.2+j.val)^2)
  by_cases he : e.1 = e.2 <;> simp [he,copies,mul_pow]

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [AddCommGroup A]

theorem band_choice (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K]
    (U : Scores (I → A)) (c r : ℕ)
    (hr : Fintype.card (I → A) ≤ r * (band U c).card)
    (hk : 16 * r * (c:ℝ)^2 * off U ≤ Fintype.card K * (Fintype.card (I → A):ℝ)) :
    ∃ (h : I → A → K) (T : Finset (I → A)) (s : Seeds T),
      T.card ≤ r ∧
      16 * energy (fun e => decode (combined s (copies (keep h U) c T)) e - target e) ≤
        15 * Fintype.card (I → A) := by
  obtain ⟨h,hh⟩ := keep_few K U
  obtain ⟨T,ht,hc⟩ := half_cover (band U c) hr
  have hit (x) (hx : x ∈ covered (band U c) T) :
      ∃ i : T, 1/2 ≤ |copies (keep h U) c T i (x,x)| ∧ |copies (keep h U) c T i (x,x)| ≤ 1 := by
    obtain ⟨t,hti,hy⟩ := (mem_filter.mp hx).2
    refine ⟨⟨t,hti⟩,?_⟩
    simpa only [copies,keep_same] using (mem_filter.mp hy).2
  have low : 16 * ∑ i : T, off (copies (keep h U) c T i) ≤ Fintype.card (I → A) := by
    simp only [shifted_off,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
    have hp : 0 < (Fintype.card K:ℝ) := by exact_mod_cast (Fintype.card_pos (α := K))
    have hv : 0 ≤ off U := sum_nonneg fun _ _ => by split <;> positivity
    have ht' : (T.card:ℝ) ≤ r := by exact_mod_cast ht
    apply le_of_mul_le_mul_left _ hp
    linarith only [hk,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 16 * T.card * (c:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_right ht' (show 0 ≤ 16 * (c:ℝ)^2 * off U by positivity)]
  obtain ⟨s,hs⟩ := fixed_choice (copies (keep h U) c T) _ hc hit low
  exact ⟨h,T,s,ht,hs⟩

end TensorCuts.OneBit
