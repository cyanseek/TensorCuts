module

public import TensorCuts.Balance

/-!
# Coordination of product distributions

A finite vector of independent (possibly different) label distributions
may be coordinated as one label. The relative error estimate works at
every positive budget, including the critical one.
-/
@[expose] public section

namespace TensorCuts.Signals
open Finset

variable {T A H J : Type} [Fintype T] [Fintype A]

/-- Probability of the entire word x. -/
def tensorLaw (p : T → A → ℝ) (x : T → A) : ℝ := ∏ t, p t (x t)

variable [DecidableEq T]

theorem tensor_total {p : T → A → ℝ} (total : ∀ t, ∑ i, p t i = 1) :
    ∑ x, tensorLaw p x = 1 := by
  unfold tensorLaw
  rw [← Fintype.prod_sum (κ := fun _ : T => A) p]
  simp [total]

theorem tensor_squares (p : T → A → ℝ) :
    ∑ x, (tensorLaw p x)^2 = ∏ t, ∑ i, (p t i)^2 := by
  rw [Fintype.prod_sum (κ := fun _ : T => A) (fun t i => (p t i)^2)]
  exact sum_congr rfl (fun _ _ => (prod_pow _ _ _).symm)

omit [DecidableEq T] [Fintype A] in
theorem tensor_cap {p : T → A → ℝ} {a : T → ℝ}
    (hp : ∀ t i, 0 < p t i) (dom : ∀ t i, p t i ≤ a t)
    (x : T → A) : tensorLaw p x ≤ ∏ t, a t := by
  have h (s : Finset T) : ∏ t ∈ s, p t (x t) ≤ ∏ t ∈ s, a t := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi]
      exact mul_le_mul (dom i (x i)) ih
        (prod_nonneg (fun t _ => (hp t (x t)).le)) ((hp i (x i)).le.trans (dom i (x i)))
  exact h univ

variable [Fintype H] [DecidableEq H] [Nonempty H] [Fintype J] [Nonempty J]

/-- A simultaneous finite-block performance bound. The product under the
square root can be evaluated coordinate by coordinate. -/
theorem tensor_agreement {p : T → A → ℝ} {a : T → ℝ} {B : ℝ}
    (hp : ∀ t i, 0 < p t i) (total : ∀ t, ∑ i, p t i = 1)
    (ha : ∀ t, 0 < a t) (cap : ∀ t i, p t i ≤ a t)
    (dom : ∏ t, a t ≤ B) (mean : 1 ≤ (Fintype.card H : ℝ) * B) :
    ∃ P : Policy (T → A) H J, Valid P (tensorLaw p) ∧
      Guarantee P (tensorLaw p) ((1 + √(∏ t, (∑ i, (p t i)^2) / a t)) * B) := by
  classical
  have pos : 0 < ∏ t, a t := prod_pos fun t _ => ha t
  have hn : 0 ≤ ∏ t, (∑ i, (p t i)^2) / a t :=
    prod_nonneg fun t _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (ha t).le
  refine agreement_of_squares (fun x => prod_pos fun t _ => hp t (x t))
    (tensor_total total) pos (tensor_cap hp cap) dom mean (Real.sqrt_nonneg _) ?_
  rw [tensor_squares, Real.sq_sqrt hn, prod_div_distrib, div_mul_cancel₀ _ pos.ne']

/-- In the iid setting the factor inside the square root is an n-th power. -/
theorem iid_agreement (n : ℕ) {p : A → ℝ} {a B : ℝ}
    (hp : ∀ i, 0 < p i) (total : ∑ i, p i = 1)
    (ha : 0 < a) (cap : ∀ i, p i ≤ a) (dom : a^n ≤ B)
    (mean : 1 ≤ (Fintype.card H : ℝ) * B) :
    ∃ P : Policy (Fin n → A) H J, Valid P (tensorLaw (fun _ => p)) ∧
      Guarantee P (tensorLaw (fun _ => p)) ((1 + √(((∑ i, (p i)^2) / a)^n)) * B) := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    tensor_agreement (p := fun _ : Fin n => p) (a := fun _ => a) (J := J)
      (fun _ => hp) (fun _ => total) (fun _ => ha) (fun _ => cap)
      (by simpa using dom) mean

/-- A strict gap in even one positive coordinate gives a base below one. -/
theorem collision_ratio_lt_one {p : A → ℝ} {a : ℝ}
    (hp : ∀ i, 0 < p i) (total : ∑ i, p i = 1)
    (ha : 0 < a) (cap : ∀ i, p i ≤ a) (gap : ∃ i, p i < a) :
    (∑ i, (p i)^2) / a < 1 := by
  obtain ⟨j, hj⟩ := gap
  rw [div_lt_one ha]
  calc
    _ < ∑ i, p i * a := by
      simp_rw [sq]
      exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (cap i) (hp i).le)
        ⟨j, mem_univ _, mul_lt_mul_of_pos_left hj (hp j)⟩
    _ = a := by rw [← sum_mul, total, one_mul]

end TensorCuts.Signals

end
