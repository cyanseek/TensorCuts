module

public import TensorCuts.Coupled

/-!
# Coupled projections of the last field

One and the same unit vector has to satisfy the inequalities for both
branches. A weighted identity can also rule out strict separation in
every dimension, even when no ordering fits the two-stage budgets.
-/

@[expose] public section

namespace TensorCuts.Multicut

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weighted_identity {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖(4:ℝ) • u - (3:ℝ) • v - (2:ℝ) • w‖^2 +
      10*‖u+v+w‖^2 + 9*‖u+v-w‖^2 + 7*‖u-v+w‖^2 = 107 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, norm_smul, hu, hv, hw, Real.norm_eq_abs]
  norm_num
  ring

theorem four_distinct (u v w : E) :
    ¬ Blocked u v w ((26/10)^2) ((17/10)^2) ((14/10)^2) ((6/10)^2) := by
  rintro ⟨hu,hv,hw,h₁,h₂,h₃,_⟩
  have he := weighted_identity hu hv hw
  linarith only [he,h₁,h₂,h₃,sq_nonneg ‖(4:ℝ) • u - (3:ℝ) • v - (2:ℝ) • w‖]

theorem all_orders_fail :
    ¬ TwoStage (26/10) (17/10) (14/10) (6/10) ∧
    ¬ TwoStage (26/10) (14/10) (17/10) (6/10) ∧
    ¬ TwoStage (26/10) (6/10) (17/10) (14/10) := by
  norm_num [two_stage_iff, capacity, max_def]

theorem projection_witness {A B C D X Y p q : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (he : X+Y = 4) (hd : p^2+q^2 ≤ 1)
    (h₁ : A < X+1+2*Real.sqrt X*p) (h₂ : B < X+1-2*Real.sqrt X*p)
    (h₃ : C < Y+1+2*Real.sqrt Y*q) (h₄ : D < Y+1-2*Real.sqrt Y*q) :
    ∃ u v w : Space, Blocked u v w A B C D := by
  let x := Real.sqrt X
  let y := Real.sqrt Y
  let z := Real.sqrt (1-p^2-q^2)
  have hp : x^2 = X := Real.sq_sqrt hx
  have hq : y^2 = Y := Real.sq_sqrt hy
  have hr : z^2 = 1-p^2-q^2 := Real.sq_sqrt (by linarith)
  have hl (u : Space) (h : ‖u‖^2 = 1) : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  change A < X+1+2*x*p at h₁
  change B < X+1-2*x*p at h₂
  change C < Y+1+2*y*q at h₃
  change D < Y+1-2*y*q at h₄
  refine ⟨point (x/2) (y/2) 0, point (x/2) (-y/2) 0, point p q z,
    hl _ ?_, hl _ ?_, hl _ ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [point, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    linarith only [hp,hq,hr,he,h₁,h₂,h₃,h₄]


theorem orthogonal_budget {x y w : E} (hw : ‖w‖ = 1)
    (ho : ⟪x,y⟫ = 0) (hx : 0 < ‖x‖^2) (hy : 0 < ‖y‖^2) :
    ⟪x,w⟫^2/‖x‖^2 + ⟪y,w⟫^2/‖y‖^2 ≤ 1 := by
  let p := ⟪x,w⟫ / ‖x‖^2
  let q := ⟪y,w⟫ / ‖y‖^2
  have he := sq_nonneg ‖w - (p • x + q • y)‖
  simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x w, real_inner_comm y w,
    ho, hw] at he
  have hp : p*‖x‖^2 = ⟪x,w⟫ := div_mul_cancel₀ _ hx.ne'
  have hq : q*‖y‖^2 = ⟪y,w⟫ := div_mul_cancel₀ _ hy.ne'
  have hp' : p*⟪x,w⟫ = ⟪x,w⟫^2/‖x‖^2 := by unfold p; ring
  have hq' : q*⟪y,w⟫ = ⟪y,w⟫^2/‖y‖^2 := by unfold q; ring
  linarith only [he, hp', hq', congrArg (p*·) hp, congrArg (q*·) hq]

theorem shared_bound {u v w : E} {A B C D : ℝ}
    (h : Blocked u v w A B C D) (hx : 0 < ‖u+v‖^2) (hy : 0 < ‖u-v‖^2) :
    ∃ X Y r s : ℝ, 0 < X ∧ 0 < Y ∧ X+Y = 4 ∧ r^2/(4*X) + s^2/(4*Y) ≤ 1 ∧
      A < X+1+r ∧ B < X+1-r ∧ C < Y+1+s ∧ D < Y+1-s := by
  obtain ⟨hu,hv,hw,h₁,h₂,h₃,h₄⟩ := h
  have ho : ⟪u+v,u-v⟫ = 0 := by
    rw [inner_sub_right, inner_add_left, inner_add_left, real_inner_comm v u,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
    ring
  have h0 := orthogonal_budget hw ho hx hy
  refine ⟨‖u+v‖^2, ‖u-v‖^2, 2*⟪u+v,w⟫, 2*⟪u-v,w⟫, hx, hy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_add_sq_real, norm_sub_sq_real, hu, hv]
    ring
  · convert h0 using 1
    ring
  · rw [norm_add_sq_real, hw] at h₁
    linarith only [h₁]
  · rw [norm_sub_sq_real, hw] at h₂
    linarith only [h₂]
  · rw [norm_add_sq_real, hw] at h₃
    linarith only [h₃]
  · rw [norm_sub_sq_real, hw] at h₄
    linarith only [h₄]


theorem shared_witness {A B C D X Y r s : ℝ}
    (hx : 0 < X) (hy : 0 < Y) (he : X+Y = 4) (hd : r^2/(4*X) + s^2/(4*Y) ≤ 1)
    (h₁ : A < X+1+r) (h₂ : B < X+1-r) (h₃ : C < Y+1+s) (h₄ : D < Y+1-s) :
    ∃ u v w : Space, Blocked u v w A B C D := by
  have n1 : 2*Real.sqrt X ≠ 0 := by positivity
  have n2 : 2*Real.sqrt Y ≠ 0 := by positivity
  apply projection_witness (p := r/(2*Real.sqrt X)) (q := s/(2*Real.sqrt Y)) hx.le hy.le he
  · rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
    norm_num
    exact hd
  · rwa [mul_div_cancel₀ _ n1]
  · rwa [mul_div_cancel₀ _ n1]
  · rwa [mul_div_cancel₀ _ n2]
  · rwa [mul_div_cancel₀ _ n2]

end TensorCuts.Multicut
