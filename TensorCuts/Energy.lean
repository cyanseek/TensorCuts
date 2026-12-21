module

public import TensorCuts.ListChannels
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# A finite energy bound for signed averaging

Each copy has the same trace and energy. If the orbit averages to a
scalar multiple of the identity then a sum of r copies can achieve the
second-moment bound, even when repetitions are allowed.
-/

@[expose] public section

namespace TensorCuts.Weighted

open Finset

variable {G Z : Type} [Fintype G] [Fintype Z]

abbrev Scores (G : Type) := G × G → ℝ

noncomputable def trace (U : Scores G) := ∑ x, U (x,x)

noncomputable def energy (U : Scores G) := ∑ e, U e ^ 2

noncomputable def diagonal (U : Scores G) := ∑ x, U (x,x) ^ 2

variable [DecidableEq G]

noncomputable def off (U : Scores G) :=
  ∑ e : G × G, if e.1 = e.2 then (0:ℝ) else U e ^ 2

noncomputable def target (e : G × G) : ℝ := if e.1 = e.2 then 1 else 0

theorem on_trace (U : Scores G) : ∑ e, U e * target e = trace U := by
  simp [Fintype.sum_prod_type,target,trace]

theorem energy_split (U : Scores G) : energy U = diagonal U + off U := by
  have he := on_trace (fun e => U e ^ 2)
  change _ = diagonal U at he
  unfold energy off
  rw [← he, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e.1 = e.2 <;> simp [h,target]

theorem error_formula (U : Scores G) (c : ℝ) :
    energy (fun e => c*U e - target e) =
      (Fintype.card G : ℝ) - 2*c*trace U + c^2*energy U := by
  have ht : ∑ e : G × G, target e ^ 2 = (Fintype.card G:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [target,ite_pow]
  change (∑ e, (c*U e - target e)^2) = _
  rw [← ht, ← on_trace]
  unfold energy
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun e _ => by ring)

theorem choose_add [Nonempty Z] (F : Z → Scores G) (a : ℝ)
    (mean : ∀ e, ∑ z, F z e = Fintype.card Z * (a * target e)) (U : Scores G) :
    ∃ z, ∑ e, U e * F z e ≤ a * trace U := by
  have he : (∑ z, ∑ e, U e * F z e) = ∑ _ : Z, a * trace U := by
    rw [sum_comm]
    simp only [← mul_sum,mean,sum_const,card_univ,nsmul_eq_mul]
    rw [← on_trace, mul_sum, mul_sum]
    exact sum_congr rfl (fun e _ => by ring)
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty he.le
  exact ⟨z,hz⟩

noncomputable def together {r : ℕ} (F : Z → Scores G) (z : Fin r → Z) : Scores G :=
  fun e => ∑ j, F (z j) e

theorem sum_copies [Nonempty Z] (F : Z → Scores G) (a P : ℝ)
    (mean : ∀ e, ∑ z, F z e = Fintype.card Z * (a * target e))
    (tr : ∀ z, trace (F z) = Fintype.card G * a)
    (bound : ∀ z, energy (F z) ≤ P) (r : ℕ) :
    ∃ z : Fin r → Z,
      trace (together F z) = r * (Fintype.card G * a) ∧
      energy (together F z) ≤ r*P + (r:ℝ)*(r-1)*(Fintype.card G * a^2) := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simp [trace,together,energy]
  | succ r ih =>
    obtain ⟨z,ht,he⟩ := ih
    obtain ⟨j,hj⟩ := choose_add F a mean (together F z)
    let z' : Fin (r+1) → Z := Fin.cons j z
    have hs (e) : together F z' e = F j e + together F z e := by
      simp [together,Fin.sum_univ_succ,z']
    have hv : trace (together F z') = trace (F j) + trace (together F z) := by
      simp [trace,hs,sum_add_distrib]
    have hp : energy (together F z') = energy (F j) + energy (together F z) +
        2*∑ e, together F z e * F j e := by
      unfold energy
      rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun e _ => by rw [hs]; ring)
    refine ⟨z',?_,?_⟩
    · rw [hv,tr,ht,Nat.cast_succ]
      ring
    · rw [ht] at hj
      rw [Nat.cast_succ]
      linarith only [hp,hj,bound j,he]

omit [DecidableEq G] in
theorem trace_bound (U : Scores G) (a : ℝ) (h : trace U = Fintype.card G * a) :
    Fintype.card G * a^2 ≤ diagonal U := by
  have hs : 0 ≤ ∑ x, (U (x,x) - a)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have he : ∑ x, (U (x,x) - a)^2 =
      diagonal U - 2*a*trace U + Fintype.card G*a^2 := by
    unfold diagonal trace
    rw [mul_sum, ← sum_sub_distrib,
      show Fintype.card G*a^2 = ∑ _ : G, a^2 by simp, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by ring)
  rw [he,h] at hs
  linarith

omit [DecidableEq G] in
theorem diagonal_bound (U : Scores G) (h : ∀ x, U (x,x) ∈ Set.Icc (0:ℝ) 1) :
    diagonal U ≤ trace U :=
  sum_le_sum fun x _ => by nlinarith [(h x).1,(h x).2]

end TensorCuts.Weighted
