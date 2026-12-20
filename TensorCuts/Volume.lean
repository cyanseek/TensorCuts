module

public import TensorCuts.Minor
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.MeanInequalities

/-!
# Volume of a full-rank minor from a Frobenius error budget

Apply the Euclidean volume bound and the arithmetic-geometric mean
inequality to a minor. The total squared norm available to the minor
is controlled by the rank of the decoded matrix.
-/

@[expose] public section

namespace TensorCuts.MatrixBound

open Finset Matrix Module

variable {s : ℕ}

theorem hadamard (A : Matrix (Fin s) (Fin s) ℝ) :
    |A.det|^2 ≤ ∏ i, ∑ j, (A i j)^2 := by
  let V := EuclideanSpace ℝ (Fin s)
  let b := EuclideanSpace.basisFun (Fin s) ℝ
  let v (i : Fin s) : V := WithLp.toLp 2 (A.row i)
  let o := b.toBasis.orientation
  let _ : Fact (finrank ℝ V = s) := ⟨by simp [V]⟩
  have hh := o.abs_volumeForm_apply_le v
  have he : b.toBasis.toMatrix v = Aᵀ := by
    ext i j
    rw [Basis.toMatrix_apply, ← Basis.equivFun_apply, OrthonormalBasis.coe_toBasis_repr]
    exact EuclideanSpace.basisFun_repr _ _ (v j) i
  rw [o.volumeForm_robust b rfl, Basis.det_apply, he, Matrix.det_transpose] at hh
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [← prod_pow] at h2
  refine h2.trans_eq (prod_congr rfl fun i _ => ?_)
  simp [v, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

theorem product_cap (hs : s ≠ 0) (x : Fin s → ℝ)
    (hx : ∀ i, 0 ≤ x i) {c : ℝ} (hc : ∑ i, x i ≤ c*s) :
    ∏ i, x i ≤ c ^ s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  have h := Real.geom_mean_le_arith_mean univ (fun _ => 1) x (by simp)
    (by simpa using hs') (fun i _ => hx i)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin, one_mul,
    Real.rpow_one] at h
  have hp : 0 ≤ ∏ i, x i := prod_nonneg fun i _ => hx i
  have h1 := h.trans ((div_le_iff₀ hs').mpr hc)
  exact (Real.rpow_inv_natCast_pow hp hs).symm.le.trans
    (pow_le_pow_left₀ (Real.rpow_nonneg hp _) h1 s)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem minor_volume (A : Matrix I I ℝ) {a : ℝ} (ha : 0 ≤ a) (hlt : a ≤ 1)
    (hb : mass (1 - A) ≤ a^2 * Fintype.card I) (hs : A.rank = s)
    {r c : Fin s → I} (hr : Function.Injective r) (hc : Function.Injective c) :
    |(A.submatrix r c).det| ≤ (1+a)^s := by
  by_cases hz : s = 0
  · have : IsEmpty (Fin s) := Fintype.card_eq_zero_iff.mp (by simpa using hz)
    rw [Matrix.det_isEmpty, hz, abs_one, pow_zero]
  have h := (mass_submatrix A hr hc).trans (mass_rank A ha hlt hb)
  rw [hs] at h
  have hv := (hadamard (A.submatrix r c)).trans
    (product_cap hz _ (fun i => sum_nonneg fun j _ => sq_nonneg _) h)
  rw [← pow_mul, mul_comm 2 s, pow_mul] at hv
  exact le_of_sq_le_sq hv (by positivity)

end TensorCuts.MatrixBound

end
