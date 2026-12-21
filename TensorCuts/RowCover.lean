module

public import TensorCuts.AdditiveRank

/-!
# Sparse exceptions can be moved between cuts

Rows and columns are counted in each arrangement separately.
Their intersection is charged only once in the matrix decomposition.
-/

@[expose] public section

namespace TensorCuts.Change

open Matrix Finset

variable {I J : Type} [Fintype I] [Fintype J]

def Covers (A : Matrix I J ℝ) (r : ℕ) :=
  ∃ (U : Finset I) (V : Finset J), #U + #V ≤ r ∧
    ∀ i j, i ∉ U → j ∉ V → A i j = 0

theorem row_bound (A : Matrix I J ℝ) (U : Finset I)
    (ha : ∀ i j, i ∉ U → A i j = 0) : A.rank ≤ #U := by
  classical
  let P := A.mulVecLin.range
  let L : P →ₗ[ℝ] (U → ℝ) :=
    { toFun := fun v i => v.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective L := by
    intro u v he
    have vanish (z : P) (i : I) (hi : i ∉ U) : z.val i = 0 := by
      obtain ⟨x,hx⟩ := z.property
      rw [← hx,mulVecLin_apply]
      simp [mulVec,dotProduct,fun j => ha i j hi]
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ U
    · exact congrFun he ⟨i,hi⟩
    · rw [vanish u i hi,vanish v i hi]
  simpa only [P,Matrix.rank,Module.finrank_pi,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

theorem cover_bound {A : Matrix I J ℝ} {r : ℕ} (hc : Covers A r) :
    Stable A r := by
  classical
  obtain ⟨U,V,h,hc⟩ := hc
  intro f
  let X := A.map f
  let Y := Matrix.of fun i j => if i ∈ U then X i j else (0:ℝ)
  have hY : Y.rank ≤ #U := row_bound Y U (by
    intro i j hi
    simp [Y,hi])
  have hZ : (X-Y).rank ≤ #V := by
    rw [← rank_transpose]
    apply row_bound _ V
    intro j i hj
    by_cases hi : i ∈ U
    · simp [Y,hi]
    · simp [Y,hi,X,hc i j hi hj]
  have add : X.rank ≤ Y.rank + (X-Y).rank := by
    simpa only [one_smul,add_sub_cancel] using rank_linear 1 1 Y (X-Y)
  exact add.trans ((Nat.add_le_add hY hZ).trans h)

omit [Fintype I] in
theorem transfer {A C : Matrix I J ℝ} {r k : ℕ} (ha : Stable A r)
    (hc : Stable C k) (s : ℤ) : Stable (A + (s:ℝ) • C) (r+k) := by
  intro f
  have he : (A+(s:ℝ) • C).map f = (1:ℝ) • A.map f + (s:ℝ) • C.map f := by
    ext i j
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      map_add,one_mul]
    simpa only [zsmul_eq_mul] using congrArg (f (A i j) + ·) (map_zsmul f s (C i j))
  rw [he]
  exact (rank_linear _ _ _ _).trans (Nat.add_le_add (ha f) (hc f))

end TensorCuts.Change
