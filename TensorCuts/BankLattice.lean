module

public import TensorCuts.Divisible
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# From a grid on the bank sum to integral factors

The original local features need not lie on a grid. Use the integer
column module, with a dimension bound from real row coordinates.
-/

@[expose] public section

namespace TensorCuts.BankBits

open Finset Matrix Module TensorCuts.MatrixBound

variable {I J : Type} [Fintype I] [Fintype J]

theorem spanning_rows (A : Matrix I J ℝ) :
    ∃ f : Fin A.rank → I, (A.submatrix f id).rank = A.rank ∧
      ∀ i, ∃ u : Fin A.rank → ℝ, ∀ j, A i j = ∑ k, A (f k) j * u k := by
  classical
  obtain ⟨f,_,hf,he⟩ := columns Aᵀ (rank_transpose A)
  refine ⟨f,(rank_transpose (A.submatrix f id)).symm.trans hf,fun i => ?_⟩
  have hm : Aᵀ.col i ∈ (Aᵀ.submatrix id f).mulVecLin.range := by
    rw [he]
    exact ⟨Pi.single i 1,mulVec_single_one _ _⟩
  obtain ⟨u,hu⟩ := hm
  exact ⟨u,fun j => (congrFun hu j).symm⟩

omit [Fintype I] in
theorem observed_zero (A : Matrix I J ℤ) (f : Fin (realM A).rank → I)
    (hf : ∀ i, ∃ u : Fin (realM A).rank → ℝ, ∀ j,
      realM A i j = ∑ k, realM A (f k) j * u k)
    (v : A.mulVecLin.range) (h0 : ∀ k, v.val (f k) = 0) :
    v = 0 := by
  obtain ⟨t,ht⟩ := v.property
  have he (i : I) : (v.val i:ℝ) = ∑ j, realM A i j * (t j:ℝ) := by
    rw [← ht]
    simp [mulVec,dotProduct,realM]
  apply Subtype.ext
  funext i
  change v.val i = 0
  apply Int.cast_injective (α := ℝ)
  obtain ⟨u,hu⟩ := hf i
  rw [he]
  simp only [hu,sum_mul]
  rw [sum_comm]
  simp only [Int.cast_zero]
  refine sum_eq_zero fun k _ => ?_
  calc
    _ = (∑ j, realM A (f k) j * (t j:ℝ)) * u k := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
    _ = 0 := by rw [← he,h0,Int.cast_zero,zero_mul]

theorem lattice_size (A : Matrix I J ℤ) :
    finrank ℤ A.mulVecLin.range ≤ (realM A).rank := by
  obtain ⟨f,_,hf⟩ := spanning_rows (realM A)
  let L : A.mulVecLin.range →ₗ[ℤ] (Fin (realM A).rank → ℤ) :=
    { toFun := fun v k => v.val (f k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Injective L := by
    intro v w h
    apply sub_eq_zero.mp
    apply observed_zero A f hf
    intro k
    exact sub_eq_zero.mpr (congrFun h k)
  simpa only [Module.finrank_pi,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hj

theorem integer_factors (A : Matrix I J ℤ) :
    ∃ (s : ℕ) (l : Fin s → I → ℤ) (r : Fin s → J → ℤ),
      s ≤ (realM A).rank ∧ ∀ i j, A i j = ∑ k, l k i * r k j := by
  classical
  let P := A.mulVecLin.range
  let B := Module.finBasis ℤ P
  let c (j : J) : P := ⟨A.col j,Pi.single j 1,mulVec_single_one _ _⟩
  refine ⟨finrank ℤ P,fun k => (B k).val,fun k j => (B.repr (c j)) k,
    lattice_size A,?_⟩
  intro i j
  have h := congrArg (fun v : P => v.val i) (B.sum_repr (c j))
  simpa only [c,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_comm,col_apply] using h.symm

theorem rational_factors (A : Matrix I J ℝ) (D : ℕ) (hd : 0 < D)
    (hD : ∀ i j, ∃ a : ℤ, (D:ℝ)*A i j = a) :
    ∃ (s : ℕ) (l : Fin s → I → ℤ) (r : Fin s → J → ℤ),
      s ≤ A.rank ∧ ∀ i j, (D:ℝ)*A i j = ((∑ k, l k i * r k j : ℤ):ℝ) := by
  choose a ha using hD
  let M := Matrix.of a
  have h : realM M = (D:ℝ) • A := by
    ext i j
    exact (ha i j).symm
  obtain ⟨s,l,r,hk,hm⟩ := integer_factors M
  rw [h,rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero
    (by positivity : (D:ℝ) ≠ 0))] at hk
  exact ⟨s,l,r,hk,fun i j => (ha i j).trans (congrArg Int.cast (hm i j))⟩

end TensorCuts.BankBits
