module

public import TensorCuts.Band

/-!
# Compile the band reduction into the original banks

Hash the translated addresses. The checksum need not be invariant under
a common translation. The diagonal alone may receive an extra wrap.
-/

@[expose] public section

namespace TensorCuts.OneBit

open Finset TensorCuts.Shortlist TensorCuts.Weighted TensorCuts.Multicut

variable {I A K J : Type} [Fintype I] [AddCommGroup A]
variable [AddCommGroup K] [Fintype K] [DecidableEq K]

omit [Fintype K] in
theorem combined_grid {p : ℝ} {U V : Scores (I → A)} (c : ℕ) (T : Finset (I → A))
    (s : Seeds T) (h : I → A → K) (he : GridDifference p U V) :
    GridDifference p (combined s (copies (keep h U) c T))
      (combined s (copies (keep h V) c T)) := by
  intro e
  have ho (i : T) := keep_grid h he (e.1+i.val,e.2+i.val)
  choose f hf using ho
  refine ⟨∑ i : T, coeff (s i) * c * f i,?_⟩
  unfold combined dot copies
  rw [← sum_sub_distrib,Int.cast_sum,sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← mul_sub,← mul_sub,hf,Int.cast_mul,Int.cast_mul,Int.cast_natCast]
  ring

omit [Fintype K] in
theorem combined_zero (c : ℕ) (T : Finset (I → A)) (s : Seeds T) (h : I → A → K) :
    combined s (copies (keep h 0) c T) = 0 := by
  funext e
  simp [combined,dot,copies,keep]

theorem grid_trans {G : Type} {U V W : Scores G} {p : ℝ}
    (h₁ : GridDifference p U V) (h₂ : GridDifference p V W) : GridDifference p U W := by
  intro e
  obtain ⟨i,hi⟩ := h₁ e
  obtain ⟨j,hj⟩ := h₂ e
  exact ⟨i+j,by rw [Int.cast_add,add_mul,← hi,← hj]; ring⟩

variable {M : J → Type} [Fintype J] [∀ j, Fintype (M j)]

noncomputable def pieces (s : J → I → Bool) (l : Factors M (I → A))
    (T : Finset (I → A)) (g : T → ℝ) (h : I → A → K) :
    Factors (fun j => T × K × M j) (I → A) :=
  fun j m x =>
    let y := x + m.1.val
    g m.1 * (if side (s j) h y = m.2.1 then (1:ℝ) else 0) * l j m.2.2 y

theorem same_widths (s : J → I → Bool) (l g : Factors M (I → A))
    (c : ℕ) (T : Finset (I → A)) (z : Seeds T) (h : I → A → K) :
    rawTable s (pieces s l T (fun i => coeff (z i) * (c:ℝ)) h)
      (pieces s g T (fun _ => 1) h) =
      combined z (copies (keep h (rawTable s l g)) c T) := by
  funext e
  rcases e with ⟨x,y⟩
  simp only [rawTable,raw,combined,dot,copies,keep,Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [gate_factor (s j),sum_mul,mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [translated_side, translated_side]
  unfold pieces
  ring

variable [DecidableEq I] [Fintype A] [DecidableEq A]

theorem band_to_lookup (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K]
    {s : J → I → Bool} {l g : Factors M (I → A)} {U : Scores (I → A)} {step : ℝ}
    (grid : GridDifference step (rawTable s l g) 0)
    (wrap : GridDifference 2 U (rawTable s l g))
    (c r : ℕ) (hr : Fintype.card (I → A) ≤ r * (band U c).card)
    (hk : 16 * r * (c:ℝ)^2 * off U ≤ Fintype.card K * (Fintype.card (I → A):ℝ)) :
    ∃ (T : Finset (I → A)) (f f' : Factors (fun j => T × K × M j) (I → A))
      (V : Scores (I → A)), T.card ≤ r ∧
      GridDifference step (rawTable s f f') 0 ∧
      GridDifference 2 V (rawTable s f f') ∧
      16 * energy (fun e => V e - target e) ≤ 15 * Fintype.card (I → A) := by
  obtain ⟨h,T,z,ht,he⟩ := band_choice K U c r hr hk
  refine ⟨T,pieces s l T (fun i => coeff (z i) * (c:ℝ)) h,
    pieces s g T (fun _ => 1) h, _,ht,?_,?_,he⟩
  · rw [same_widths, ← combined_zero c T z h]
    exact combined_grid c T z h grid
  · rw [same_widths]
    exact grid_trans (decode_grid _) (combined_grid c T z h wrap)

end TensorCuts.OneBit
