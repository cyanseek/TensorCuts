module

public import TensorCuts.ThreeFields

/-!
# Planar placements can miss a four-bank price obstruction

The four sign inequalities, all strict at cap one, would put the
Gram matrix in the interior of the tetrahedron of sign correlations.
Its determinant would be positive, contrary to planarity.
-/

@[expose] public section

namespace TensorCuts.Multicut

open scoped RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem cubic (x y z : ℝ)
    (h₁ : 0 < 1+x+y+z) (h₂ : 0 < 1+x-y-z)
    (h₃ : 0 < 1-x+y-z) (h₄ : 0 < 1-x-y+z) :
    0 < 1-x^2-y^2-z^2+2*x*y*z := by
  have hp := add_pos
    (add_pos (mul_pos (mul_pos h₁ h₂) h₃) (mul_pos (mul_pos h₁ h₂) h₄))
    (add_pos (mul_pos (mul_pos h₁ h₃) h₄) (mul_pos (mul_pos h₂ h₃) h₄))
  linarith only [hp]

theorem gram_zero (u v w : Plane) :
    ‖u‖^2*‖v‖^2*‖w‖^2 - ⟪u,v⟫^2*‖w‖^2 - ⟪u,w⟫^2*‖v‖^2 - ⟪v,w⟫^2*‖u‖^2
      + 2*⟪u,v⟫*⟪u,w⟫*⟪v,w⟫ = 0 := by
  simp [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  ring

theorem no_planar_triple (u v w : Plane) : ¬ Triple u v w 1 1 := by
  rintro ⟨hu,hv,hw,h₁,h₂,h₃,h₄⟩
  have g₁ := pow_lt_pow_left₀ h₁ (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have g₂ := pow_lt_pow_left₀ h₂ (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have g₃ := pow_lt_pow_left₀ h₃ (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have g₄ := pow_lt_pow_left₀ h₄ (by norm_num) (by decide : (2:ℕ) ≠ 0)
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_sub_left,
    hu,hv,hw] at g₁ g₂ g₃ g₄
  have hp := cubic ⟪u,v⟫ ⟪u,w⟫ ⟪v,w⟫
    (by linarith only [g₁]) (by linarith only [g₂])
    (by linarith only [g₃]) (by linarith only [g₄])
  have h := gram_zero u v w
  rw [hu,hv,hw] at h
  linarith only [h,hp]

/-- No planar two-hub separation even at cap one on all four splits. -/
theorem plane_fails (x y : Fin 3 → Plane) :
    ∃ s : Bool × Bool, ∀ p q : Plane,
      price x y ≤ cost (chooseSide (pattern s) x y) (chooseSide (pattern s) y x) p q 1 := by
  by_contra! h
  let e : Plane := !₂[1,0]
  have he : ‖e‖ = 1 := by
    have ht : ‖e‖^2 = 1 := by simp [e, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg e]
  have hb : budget 1 1 = fun _ => 1 := by funext s; simp [budget]
  obtain ⟨u,hu⟩ := (placement_iff e he pattern (budget 1 1)
    (by rw [hb]; intro; norm_num)).mp ⟨x,y,by rw [hb]; exact h⟩
  exact no_planar_triple _ _ _ ((patterns_iff u 1 1).mp hu)

/-- The same test succeeds in three dimensions with a larger cap. -/
theorem space_succeeds :
    ∃ x y : Fin 3 → Space, ∀ s : Bool × Bool, ∃ p q : Space,
      cost (chooseSide (pattern s) x y) (chooseSide (pattern s) y x) p q (3/2)
        < price x y := by
  have h := (four_banks (a := 3/2) (c := 3/2) (by norm_num) (by norm_num)).mpr
    (by norm_num)
  simpa [budget] using h

end TensorCuts.Multicut
