module

public import TensorCuts.Feedback
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# Simultaneous optimality for every convex load penalty

The slope between the two odd integers around the mean gives an
affine lower bound at every possible load. A separate induction
uses the same idea conditionally on each online prefix.
-/

@[expose] public section

namespace TensorCuts.Completion

open Finset

variable {n : ℕ} {φ : ℝ → ℝ}

noncomputable def risk (φ : ℝ → ℝ) (f : Rule n) := ∑ y, φ (load f y)

noncomputable def line (φ : ℝ → ℝ) (m x : ℝ) :=
  φ (m-1) + (x-(m-1)) * ((φ (m+1)-φ (m-1))/2)

theorem outside (cv : ConvexOn ℝ Set.univ φ) {m x : ℝ}
    (far : x ≤ m-1 ∨ m+1 ≤ x) : line φ m x ≤ φ x := by
  unfold line
  rcases far with h | h
  · rcases h.eq_or_lt with e | lt
    · rw [e]
      linarith
    have key := cv.secant_mono_aux1 (Set.mem_univ x) (Set.mem_univ (m+1)) lt (by linarith)
    linarith only [key]
  · rcases h.eq_or_lt with e | lt
    · rw [← e]
      linarith
    have key := cv.secant_mono_aux1 (Set.mem_univ (m-1)) (Set.mem_univ x) (by linarith) lt
    linarith only [key]

theorem line_exact {m x : ℝ} (edge : x = m-1 ∨ x = m+1) : line φ m x = φ x := by
  unfold line
  rcases edge with rfl | rfl <;> ring

theorem odd_far {k m : ℕ} (odd : k % 2 = 1) (even : m % 2 = 0) :
    (k : ℝ) ≤ (m : ℝ)-1 ∨ (m : ℝ)+1 ≤ k := by
  have : k+1 ≤ m ∨ m+1 ≤ k := by omega
  rcases this with h | h
  · left
    rw [le_sub_iff_add_le]
    exact_mod_cast h
  · right
    exact_mod_cast h

private theorem line_total (f : Rule n) (m : ℝ) (φ : ℝ → ℝ) :
    (∑ y, line φ m (load f y)) =
    (2:ℝ)^n * φ (m-1) + (4^n - (2:ℝ)^n * (m-1)) * ((φ (m+1)-φ (m-1))/2) := by
  have tot : (∑ y, (load f y : ℝ)) = 4^n := by exact_mod_cast load_sum f
  simp only [line, sum_add_distrib, ← sum_mul, sum_sub_distrib, tot, sum_const, card_univ,
    Output, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

/-- No deterministic completion, even with the full input, has
smaller convex cost than closing the one-bit feedback loop. -/
theorem closed_optimal (cv : ConvexOn ℝ Set.univ φ) {f : Rule (n+1)} (ok : Valid f) :
    risk φ (closed (n+1)) ≤ risk φ f := by
  let m : ℝ := ((2^(n+1) : ℕ) : ℝ)
  have hit (y : Output (n+1)) : line φ m (load (closed (n+1)) y) = φ (load (closed (n+1)) y) := by
    apply line_exact
    rcases uniform_gap y with h | h
    · left
      rw [eq_sub_iff_add_eq]
      unfold m
      exact_mod_cast h
    · right
      unfold m
      exact_mod_cast h
  have even : 2^(n+1) % 2 = 0 := by rw [pow_succ]; omega
  unfold risk
  rw [← sum_congr rfl (fun y _ => hit y), line_total, ← line_total f m]
  exact sum_le_sum fun y _ => outside cv (odd_far (odd_load f ok y) even)


noncomputable def branch (φ : ℝ → ℝ) (x : ℝ) := φ (2*x-1) + φ (2*x+1)

theorem branch_convex (cv : ConvexOn ℝ Set.univ φ) :
    ConvexOn ℝ Set.univ (branch φ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb h
  have left := cv.2 (Set.mem_univ (2*x-1)) (Set.mem_univ (2*y-1)) ha hb h
  have right := cv.2 (Set.mem_univ (2*x+1)) (Set.mem_univ (2*y+1)) ha hb h
  simp only [smul_eq_mul] at left right ⊢
  rw [show a*(2*x-1)+b*(2*y-1) = 2*(a*x+b*y)-1 by linarith] at left
  rw [show a*(2*x+1)+b*(2*y+1) = 2*(a*x+b*y)+1 by linarith] at right
  unfold branch
  linarith

theorem best_children (cv : ConvexOn ℝ Set.univ φ) {r s k : ℕ}
    (a : r % 2 = 1) (b : s % 2 = 1) (sum : r+s = 4*k) :
    branch φ k ≤ φ r + φ s := by
  have even : (2*k) % 2 = 0 := by omega
  have u := outside cv (odd_far a even)
  have v := outside cv (odd_far b even)
  have total : (r:ℝ)+s = 4*k := by exact_mod_cast sum
  unfold line at u v
  push_cast at u v
  unfold branch
  have e := congrArg (fun z : ℝ => z * (φ (2*k+1)-φ (2*k-1))) total
  linarith only [u, v, e]


theorem online_step (cv : ConvexOn ℝ Set.univ φ) {f : ∀ k, Rule k} (ok : Causal f) :
    risk (branch φ) (f n) ≤ risk φ (f (n+1)) := by
  unfold risk
  rw [split_outputs]
  exact sum_le_sum fun y _ => best_children cv (odd_load _ (ok.valid _) _)
    (odd_load _ (ok.valid _) _) (child_sum ok y)

theorem lag_step (c : Bool) (n : ℕ) (φ : ℝ → ℝ) :
    risk φ (lag c (n+1)) = risk (branch φ) (lag c n) := by
  unfold risk
  rw [split_outputs]
  apply sum_congr rfl
  intro y _
  let L := load (lag c n) y
  let U := load (lag c (n+1)) (Fin.cons false y)
  let V := load (lag c (n+1)) (Fin.cons true y)
  change φ U + φ V = φ (2*(L:ℝ)-1) + φ (2*(L:ℝ)+1)
  have order : (U+1 = 2*L ∧ V = 2*L+1) ∨ (V+1 = 2*L ∧ U = 2*L+1) := nearest c y
  have low (v : ℕ) (e : v+1 = 2*L) : (v:ℝ) = 2*(L:ℝ)-1 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast e
  have high (v : ℕ) (e : v = 2*L+1) : (v:ℝ) = 2*(L:ℝ)+1 := by exact_mod_cast e
  rcases order with ⟨u,v⟩ | ⟨v,u⟩
  · rw [low U u, high V v]
  · rw [low V v, high U u, add_comm]

/-- Across all causal rules and for every length, one stored flag
suffices to minimize every convex function summed over output loads. -/
theorem lag_optimal (cv : ConvexOn ℝ Set.univ φ) {f : ∀ k, Rule k} (ok : Causal f)
    (c : Bool) (n : ℕ) : risk φ (lag c n) ≤ risk φ (f n) := by
  induction n generalizing φ with
  | zero =>
    have eq : lag c 0 = f 0 := Subsingleton.elim _ _
    rw [eq]
  | succ n ih =>
    rw [lag_step]
    exact (ih (branch_convex cv)).trans (online_step cv ok)

end TensorCuts.Completion

end
