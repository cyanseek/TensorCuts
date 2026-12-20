module

public import TensorCuts.ConvexLoad
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Exact distance to the uniform word law

With no delay the optimal total variation is 1/4 for every
positive length. One symbol of lookahead in the reversed cyclic
implementation gives the unrestricted optimum 1/2^(length+1).
-/

@[expose] public section

namespace TensorCuts.Completion

open Finset

variable {n : ℕ}

noncomputable def dev (m x : ℝ) := |x-m|

theorem dev_convex (m : ℝ) : ConvexOn ℝ Set.univ (dev m) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb h
  simp only [dev, smul_eq_mul]
  have e : a*x + b*y - m = a*(x-m) + b*(y-m) := by
    linear_combination m * h
  rw [e]
  exact (abs_add_le _ _).trans_eq (by
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

noncomputable def tv (f : Rule n) := risk (dev (2^n)) f / (2 * 4^n)

theorem closed_risk (n : ℕ) :
    risk (dev (2^(n+1))) (closed (n+1)) = 2^(n+1) := by
  have e (y : Output (n+1)) :
      dev (2^(n+1)) (load (closed (n+1)) y) = 1 := by
    unfold dev
    rcases uniform_gap y with h | h
    · have a : (load (closed (n+1)) y : ℝ)+1 = 2^(n+1) := by exact_mod_cast h
      rw [show (load (closed (n+1)) y : ℝ) - 2^(n+1) = -1 by linarith]
      simp
    · have a : (load (closed (n+1)) y : ℝ) = 2^(n+1) + 1 := by exact_mod_cast h
      rw [a]
      simp
  unfold risk
  rw [sum_congr rfl (fun y _ => e y)]
  simp [Output]

private theorem unit_risk (c : Bool) :
    risk (dev 2) (lag c 1) = 2 := by
  rw [lag_step c 0]
  have init (y : Output 0) : load (lag c 0) y = 1 := by
    rw [← part_total]
    cases c <;> simp [part_zero]
  unfold risk
  simp_rw [init]
  norm_num [branch, dev, Output]

private theorem branch_abs {m x : ℝ} (far : x ≤ m-1 ∨ m+1 ≤ x) :
    branch (dev (2*m)) x = 4 * dev m x := by
  unfold branch dev
  rcases far with h | h
  · rw [abs_of_nonpos (show 2*x-1-2*m ≤ 0 by linarith),
      abs_of_nonpos (show 2*x+1-2*m ≤ 0 by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonneg (show 0 ≤ 2*x-1-2*m by linarith),
      abs_of_nonneg (show 0 ≤ 2*x+1-2*m by linarith), abs_of_nonneg (by linarith)]
    ring

theorem lag_risk (c : Bool) (n : ℕ) :
    risk (dev (2^(n+1))) (lag c (n+1)) = 2*4^n := by
  induction n with
  | zero => simpa using unit_risk c
  | succ n ih =>
    have h (y : Output (n+1)) :
        branch (dev (2^(n+1+1))) (load (lag c (n+1)) y) =
        4 * dev (2^(n+1)) (load (lag c (n+1)) y) := by
      rw [pow_succ']
      have far := odd_far (odd_load _ (lag_valid c _) y)
        (show 2^(n+1) % 2 = 0 by rw [pow_succ]; omega)
      push_cast at far
      exact branch_abs far
    rw [lag_step]
    unfold risk at ih ⊢
    rw [sum_congr rfl (fun y _ => h y), ← mul_sum, ih]
    ring


theorem closed_tv (n : ℕ) : tv (closed (n+1)) = 1 / (2^(n+2)) := by
  rw [tv, closed_risk]
  have e : (4:ℝ)^(n+1) = ((2:ℝ)^(n+1))^2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [e, show (2:ℝ)^(n+2) = 2^(n+1)*2 by ring]
  field_simp

theorem lag_tv (c : Bool) (n : ℕ) : tv (lag c (n+1)) = 1/4 := by
  rw [tv, lag_risk, pow_succ]
  field_simp

theorem any_tv {f : Rule (n+1)} (ok : Valid f) : 1 / (2:ℝ)^(n+2) ≤ tv f := by
  rw [← closed_tv n, tv, tv]
  exact div_le_div_of_nonneg_right (closed_optimal (dev_convex _) ok) (by positivity)

theorem causal_tv {f : ∀ k, Rule k} (ok : Causal f) (n : ℕ) :
    1/4 ≤ tv (f (n+1)) := by
  rw [← lag_tv true n, tv, tv]
  exact div_le_div_of_nonneg_right (lag_optimal (dev_convex _) ok true _) (by positivity)

end TensorCuts.Completion

end
