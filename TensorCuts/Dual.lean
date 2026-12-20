module

public import TensorCuts.Projection

/-!
# Dual certificates for the shared projection test

A single nonnegative squared norm certifies that four strict signed
length inequalities cannot hold together. The weights need not come
from a numerical solver.
-/

@[expose] public section

namespace TensorCuts.Multicut

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem residual_identity {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (a b k : ℝ) :
    2*‖w - (a • (u+v) + b • (u-v))‖^2 +
      (k-a^2+a)*‖u+v+w‖^2 + (k-a^2-a)*‖u+v-w‖^2 +
      (k-b^2+b)*‖u-v+w‖^2 + (k-b^2-b)*‖u-v-w‖^2 =
        2*((k-a^2)+(k-b^2)+4*k+1) := by
  have ho : ⟪u+v,u-v⟫ = 0 := by
    rw [inner_sub_right, inner_add_left, inner_add_left, real_inner_comm v u,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
    ring
  rw [norm_sub_sq_real, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (u+v) w, real_inner_comm (u-v) w, norm_add_sq_real (a • (u+v)),
    real_inner_smul_right, real_inner_smul_left, ho]
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, hu, hv, hw]
  ring

theorem dual_excludes {a b k A B C D : ℝ}
    (hp : |a| ≤ k-a^2) (hq : |b| ≤ k-b^2)
    (h : 0 < (k-a^2)+(k-b^2))
    (hc : 2*((k-a^2)+(k-b^2)+4*k+1) ≤
      (k-a^2+a)*A + (k-a^2-a)*B + (k-b^2+b)*C + (k-b^2-b)*D) (u v w : E) :
    ¬ Blocked u v w A B C D := by
  rintro ⟨hu,hv,hw,h₁,h₂,h₃,h₄⟩
  let t := min (min (‖u+v+w‖^2-A) (‖u+v-w‖^2-B)) (min (‖u-v+w‖^2-C) (‖u-v-w‖^2-D))
  have ht : 0 < t := lt_min (lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂))
    (lt_min (sub_pos.mpr h₃) (sub_pos.mpr h₄))
  obtain ⟨ha,hb⟩ := abs_le.mp hp
  obtain ⟨hc',hd⟩ := abs_le.mp hq
  have t₁ : t ≤ ‖u+v+w‖^2-A := (min_le_left _ _).trans (min_le_left _ _)
  have t₂ : t ≤ ‖u+v-w‖^2-B := (min_le_left _ _).trans (min_le_right _ _)
  have t₃ : t ≤ ‖u-v+w‖^2-C := (min_le_right _ _).trans (min_le_left _ _)
  have t₄ : t ≤ ‖u-v-w‖^2-D := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [residual_identity hu hv hw a b k, hc, mul_pos h ht,
    sq_nonneg ‖w - (a • (u+v) + b • (u-v))‖,
    mul_le_mul_of_nonneg_left t₁ (show 0 ≤ k-a^2+a by linarith only [ha]),
    mul_le_mul_of_nonneg_left t₂ (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left t₃ (show 0 ≤ k-b^2+b by linarith only [hc']),
    mul_le_mul_of_nonneg_left t₄ (sub_nonneg.mpr hd)]

end TensorCuts.Multicut
