module

public import TensorCuts.WeightedGate

/-!
# No cost in precision for the weighted reduction

Each raw term is expanded on its own split. The same integer operator on
the readout preserves the grid and every modular correction separately.
-/

@[expose] public section

namespace TensorCuts.Weighted

open Finset TensorCuts.Shortlist TensorCuts.Multicut

variable {I A K J : Type} [Fintype I] [AddCommGroup A]
variable [AddCommGroup K] [Fintype K] [DecidableEq K] {r : ℕ}

def GridDifference {G : Type} (p : ℝ) (U V : Scores G) :=
  ∀ e, ∃ j : ℤ, U e - V e = j*p

omit [Fintype K] [AddCommGroup A] in
theorem keep_grid {p : ℝ} {U V : Scores (I → A)} (h : I → A → K)
    (he : GridDifference p U V) :
    GridDifference p (keep h U) (keep h V) := by
  rintro ⟨x,y⟩
  obtain ⟨j,hj⟩ := he (x,y)
  by_cases ha : check h x = check h y
  · exact ⟨j,by simpa [keep,ha] using hj⟩
  · exact ⟨0,by simp [keep,ha]⟩

theorem moved_grid {p : ℝ} {U V : Scores (I → A)} (z : Choice I A)
    (he : GridDifference p U V) :
    GridDifference p (moved U z) (moved V z) := by
  intro e
  obtain ⟨j,hj⟩ := he (e.1+z.1,e.2+z.1)
  unfold moved
  rw [← mul_sub,hj]
  unfold phase
  split
  · exact ⟨j, by ring⟩
  · exact ⟨-j, by rw [Int.cast_neg]; ring⟩

omit [Fintype K] in
theorem amplify_grid {p : ℝ} {U V : Scores (I → A)} (c : ℕ) (h : I → A → K)
    (z : Fin r → Choice I A) (he : GridDifference p U V) :
    GridDifference p (amplify c h z U) (amplify c h z V) := by
  intro e
  have he' (i : Fin r) := moved_grid (z i) (keep_grid h he) e
  choose f hf using he'
  refine ⟨(c:ℤ) * ∑ i, f i,?_⟩
  unfold amplify together
  rw [← mul_sub, ← sum_sub_distrib,Int.cast_mul,Int.cast_natCast,Int.cast_sum,mul_assoc,sum_mul]
  simp only [hf]

omit [Fintype K] in
theorem amplify_zero (c : ℕ) (h : I → A → K) (z : Fin r → Choice I A) :
    amplify c h z 0 = 0 := by
  funext e
  simp [amplify,together,moved,keep]

variable {M : J → Type} [Fintype J] [∀ j, Fintype (M j)]

noncomputable def rawTable (s : J → I → Bool) (l g : Factors M (I → A)) : Scores (I → A) :=
  fun e => raw s l g e.1 e.2

noncomputable def channels (s : J → I → Bool) (l : Factors M (I → A))
    (c : ℕ) (h : I → A → K) (z : Fin r → Choice I A) :
    Factors (fun j => Fin r × K × M j) (I → A) :=
  fun j m x =>
    let t := z m.1
    c * bitSign (side (s j) t.2 x) *
      (if side (s j) h (x+t.1) = m.2.1 then (1:ℝ) else 0) *
      l j m.2.2 (x+t.1)

theorem same_banks (s : J → I → Bool) (l g : Factors M (I → A))
    (c : ℕ) (h : I → A → K) (z : Fin r → Choice I A) :
    rawTable s (channels s l c h z) (channels s g 1 h z) =
      amplify c h z (rawTable s l g) := by
  funext e
  rcases e with ⟨x,y⟩
  simp only [rawTable, raw, amplify, together, moved, keep, Fintype.sum_prod_type]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [phase_factor (s j), gate_factor (s j), sum_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [translated_side, translated_side]
  simp only [channels,Nat.cast_one]
  ring

variable [Fintype A] [DecidableEq I] [DecidableEq A]

/-- With a positive trace and diagonal energy at most the trace, the
multiplier for each bank times squared cosine is bounded by twelve.
Neither the output grid nor the wrap period is changed. -/
theorem cosine_to_lookup {s : J → I → Bool} {l g : Factors M (I → A)}
    {U : Scores (I → A)} {step period : ℝ}
    (grid : GridDifference step (rawTable s l g) 0)
    (wrap : GridDifference period U (rawTable s l g))
    (hpos : 0 < trace U) (hdiag : diagonal U ≤ trace U) :
    ∃ (r k : ℕ) (f f' : Factors (fun j => Fin r × Fin k × M j) (I → A))
      (V : Scores (I → A)),
      (r:ℝ)*k*(trace U)^2 ≤ 12 * Fintype.card (I → A) * energy U ∧
      GridDifference step (rawTable s f f') 0 ∧
      GridDifference period V (rawTable s f f') ∧
      8 * energy (fun e => V e - target e) ≤ 7 * Fintype.card (I → A) := by
  let N : ℝ := Fintype.card (I → A)
  have hp : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := I → A))
  let a := trace U / N
  let b := diagonal U / N
  let v := off U / N
  have ha : 0 < a := div_pos hpos hp
  have hb : b ≤ a := div_le_div_of_nonneg_right hdiag hp.le
  have ht : trace U = N * a := (mul_div_cancel₀ _ hp.ne').symm
  have hd : diagonal U = N * b := (mul_div_cancel₀ _ hp.ne').symm
  have ho : off U = N * v := (mul_div_cancel₀ _ hp.ne').symm
  obtain ⟨c,r,k,hk,h,z,hw,he⟩ := weighted_amplification U ha ht hd ho hb
  refine ⟨r,k,channels s l c h z, channels s g 1 h z, amplify c h z U,?_,?_,?_,he⟩
  · rw [ht,energy_split,hd,ho]
    change (r:ℝ)*k*(N*a)^2 ≤ 12*N*(N*b+N*v)
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg N)]
  · rw [same_banks, ← amplify_zero c h z]
    exact amplify_grid c h z grid
  · rw [same_banks]
    exact amplify_grid c h z wrap

end TensorCuts.Weighted
