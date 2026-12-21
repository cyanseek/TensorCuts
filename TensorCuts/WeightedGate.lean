module

public import TensorCuts.Orbit

/-!
# Removing off-diagonal energy with a single separable gate
-/

@[expose] public section

namespace TensorCuts.Weighted

open Finset TensorCuts.Shortlist

variable {I A K : Type} [Fintype I] [AddCommGroup K] [DecidableEq K]

noncomputable def keep (h : I → A → K) (U : Scores (I → A)) : Scores (I → A) :=
  fun e => (if check h e.1 = check h e.2 then (1:ℝ) else 0) * U e

theorem keep_same (h : I → A → K) (U : Scores (I → A)) (x : I → A) :
    keep h U (x,x) = U (x,x) := by simp [keep]

variable [Fintype A] [DecidableEq I] [DecidableEq A]

omit [DecidableEq A] in
theorem keep_trace (h : I → A → K) (U : Scores (I → A)) :
    trace (keep h U) = trace U := by simp only [trace,keep_same]

omit [DecidableEq A] in
theorem keep_diag (h : I → A → K) (U : Scores (I → A)) :
    diagonal (keep h U) = diagonal U := by simp only [diagonal,keep_same]

theorem weighted_collision (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K]
    (U : Scores (I → A)) (e : (I → A) × (I → A)) :
    Fintype.card K * (∑ h : I → A → K,
      if e.1 = e.2 then (0:ℝ) else (keep h U e)^2) =
      ∑ _ : I → A → K, if e.1 = e.2 then (0:ℝ) else (U e)^2 := by
  by_cases he : e.1 = e.2
  · simp [he]
  have hh : Fintype.card K * (∑ h : I → A → K,
      if check h e.1 = check h e.2 then (1:ℝ) else 0) = Fintype.card (I → A → K) := by
    exact_mod_cast exact_collision K he
  have hw (h : I → A → K) : (keep h U e)^2 =
      (if check h e.1 = check h e.2 then (1:ℝ) else 0) * (U e)^2 := by
    unfold keep
    split <;> simp
  simp only [he,ite_false,hw,← sum_mul,← mul_assoc,hh,sum_const,card_univ,nsmul_eq_mul]

theorem keep_few (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K]
    (U : Scores (I → A)) :
    ∃ h : I → A → K, Fintype.card K * off (keep h U) ≤ off U := by
  have he : (∑ h : I → A → K, Fintype.card K * off (keep h U)) =
      ∑ _ : I → A → K, off U := by
    unfold off
    rw [← mul_sum,sum_comm, mul_sum, sum_comm (s := (univ : Finset (I → A → K)))]
    exact sum_congr rfl (fun e _ => weighted_collision K U e)
  obtain ⟨h,_,hh⟩ := exists_le_of_sum_le univ_nonempty he.le
  exact ⟨h,hh⟩

variable [AddCommGroup A]

noncomputable def amplify {r : ℕ} (c : ℕ) (h : I → A → K) (z : Fin r → Choice I A)
    (U : Scores (I → A)) : Scores (I → A) :=
  fun e => c * together (moved (keep h U)) z e

theorem weighted_amplification (U : Scores (I → A)) {a b v : ℝ}
    (ha : 0 < a) (ht : trace U = Fintype.card (I → A) * a)
    (hd : diagonal U = Fintype.card (I → A) * b)
    (ho : off U = Fintype.card (I → A) * v) (hba : b ≤ a) :
    ∃ (c r k : ℕ) (_ : NeZero k) (h : I → A → Fin k) (z : Fin r → Choice I A),
      (r:ℝ)*k*a^2 ≤ 12*(b+v) ∧
      8 * energy (fun e => amplify c h z U e - target e) ≤ 7*Fintype.card (I → A) := by
  let N : ℝ := Fintype.card (I → A)
  have hp : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := I → A))
  have hs : a^2 ≤ b := le_of_mul_le_mul_left ((trace_bound U a ht).trans_eq hd) hp
  have hv : 0 ≤ v := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_zero]
    change 0 ≤ Fintype.card (I → A) * v
    rw [← ho]
    exact sum_nonneg (fun e _ => by split <;> positivity)
  obtain ⟨c,r,k,_,_,hk,hc,_,hr1,hr2,hkv,hw⟩ := choose_parameters ha hs hba hv
  let hk' : NeZero k := ⟨hk.ne'⟩
  obtain ⟨h,hh⟩ := keep_few (Fin k) U
  rw [Fintype.card_fin,ho] at hh
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hl : 4 * off (keep h U) ≤ N * b := by
    apply le_of_mul_le_mul_left _ hkpos
    change k * off (keep h U) ≤ N * v at hh
    linarith only [hh, mul_le_mul_of_nonneg_left hkv hp.le]
  have hm : trace (keep h U) = Fintype.card (I → A) * a := by rw [keep_trace,ht]
  have ht' (j) : trace (moved (keep h U) j) = Fintype.card (I → A) * a := by
    rw [moved_trace,hm]
  have he (j) : energy (moved (keep h U) j) ≤ N * (5*b/4) := by
    rw [moved_energy,energy_split,keep_diag,hd]
    change N*b + _ ≤ N * (5*b/4)
    linarith only [hl]
  obtain ⟨z,hz,hz'⟩ := sum_copies _ _ _ (moved_mean (keep h U) a hm) ht' he r
  refine ⟨c,r,k,hk',h,z,hw,?_⟩
  unfold amplify
  rw [error_formula,hz]
  exact amplified_energy hp ha hc hr1 hr2 hz'

end TensorCuts.Weighted
