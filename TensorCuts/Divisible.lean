module

public import TensorCuts.Minor

/-!
# Divisibility of a full minor after a register wrap

Expand by rows over the integers. A nonzero term can use at most
the real rank of the unwrapped integer matrix in uncorrected rows.
-/

@[expose] public section

namespace TensorCuts.MatrixBound

open Finset Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def mixed (A B : Matrix I I ℤ) (s : Finset I) : Matrix I I ℤ :=
  Matrix.of (s.piecewise A.row B.row)

noncomputable def realM (A : Matrix I J ℤ) := A.map (Int.castRingHom ℝ)

theorem selected_rows (A B : Matrix I I ℤ) (s : Finset I)
    (h : (mixed A B s).det ≠ 0) : #s ≤ (realM A).rank := by
  have he : (realM (mixed A B s)).det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix _).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr h
  have hl := (linearIndependent_rows_of_det_ne_zero he).comp
    (fun i : s => i.val) Subtype.val_injective
  have hm : LinearIndependent ℝ ((realM A).submatrix (fun i : s => i.val) id).row := by
    have hh : ((realM A).submatrix (fun i : s => i.val) id).row =
        (realM (mixed A B s)).row ∘ (fun i : s => i.val) := by
      funext i j
      simp [realM, mixed, Finset.piecewise, i.property]
    rw [hh]
    exact hl
  have hcard := hm.rank_matrix
  rw [Fintype.card_coe] at hcard
  rw [← hcard]
  exact rank_submatrix_le _ _ _

theorem mixed_det (A B : Matrix I I ℤ) (s : Finset I) (M : ℤ) :
    (mixed A (M • B) s).det = M ^ (Fintype.card I - #s) * (mixed A B s).det := by
  let c (i : I) : ℤ := if i ∈ s then 1 else M
  have he : (mixed A (M • B) s).row = fun i => c i • (mixed A B s).row i := by
    funext i j
    by_cases hi : i ∈ s
    · simp [mixed, Finset.piecewise, c, hi]
    · simp only [mixed, Matrix.row_apply, of_apply, Finset.piecewise, c, ite_eq_right hi,
        Matrix.smul_apply, Pi.smul_apply]
  have hc : ∏ i, c i = M ^ (Fintype.card I - #s) := by
    unfold c
    rw [prod_ite]
    simp only [prod_const_one, one_mul, prod_const]
    congr 1
    rw [← card_compl]
    congr 1
    ext i
    simp
  change detRowAlternating (mixed A (M • B) s).row = _
  rw [he, AlternatingMap.map_smul_univ, hc, smul_eq_mul]
  rfl

theorem div_det (A B : Matrix I I ℤ) (M : ℤ) :
    M ^ (Fintype.card I - (realM A).rank) ∣ (A + M • B).det := by
  change _ ∣ detRowAlternating (A.row + (M • B).row)
  rw [AlternatingMap.map_add_univ]
  refine dvd_sum fun s _ => ?_
  change _ ∣ (mixed A (M • B) s).det
  rw [mixed_det]
  by_cases hz : (mixed A B s).det = 0
  · simp [hz]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le_sub_left (selected_rows A B s hz) _)) _

theorem real_det (A : Matrix I I ℤ) : (realM A).det = (A.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det A).symm

theorem arith_volume {M : ℤ} (A B : Matrix I I ℤ)
    (h : (realM (A + M • B)).det ≠ 0) :
    (M : ℝ) ^ (Fintype.card I - (realM A).rank) ≤ |(realM (A + M • B)).det| := by
  rw [real_det] at h ⊢
  have hn : (A + M • B).det ≠ 0 := by exact_mod_cast h
  have hd := div_det A B M
  have hb := Int.le_of_dvd (abs_pos.mpr hn) (show
    M ^ (Fintype.card I - (realM A).rank) ∣ |(A + M • B).det| by
      rcases abs_choice ((A + M • B).det) with e|e
      · rwa [e]
      · rwa [e, dvd_neg])
  exact_mod_cast hb

variable {s : ℕ}

/-- Admissibility only constrains the full unwrapped sum, with any
real factorization allowed. -/
structure Register (S M : ℤ) (X U : Matrix I I ℝ) : Prop where
  grid : ∀ i j, Filtering.OnGrid S (X i j)
  readout : ∀ i j, Filtering.Read M (X i j) (U i j)

omit [DecidableEq I] [Fintype I] in
theorem encode {S M : ℤ} {X U : Matrix I I ℝ} (h : Register S M X U) :
    ∃ A B : Matrix I I ℤ, realM A = (S : ℝ) • X ∧
      realM (A + (S*M) • B) = (S : ℝ) • U := by
  choose a ha using fun i j => h.grid i j
  choose b hb using fun i j => h.readout i j
  refine ⟨Matrix.of a, Matrix.of b, ?_, ?_⟩
  · ext i j
    exact (ha i j).symm
  · ext i j
    change ((a i j + S * M * b i j : ℤ) : ℝ) = S * U i j
    push_cast
    rw [← ha, mul_assoc (S : ℝ) M, ← hb]
    ring

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem Register.restrict {S M : ℤ} {X U : Matrix I I ℝ} (h : Register S M X U)
    (r c : J → I) : Register S M (X.submatrix r c) (U.submatrix r c) :=
  ⟨fun i j => h.grid (r i) (c j), fun i j => h.readout (r i) (c j)⟩

theorem readout_volume {S M : ℤ} (hs : 0 < S)
    {X U : Matrix I I ℝ} (h : Register S M X U) (hn : U.det ≠ 0) :
    ((S*M : ℤ) : ℝ) ^ (Fintype.card I - X.rank) ≤ (S : ℝ) ^ Fintype.card I * |U.det| := by
  obtain ⟨A,B,hx,hu⟩ := encode h
  have hp : (0 : ℝ) < S := by exact_mod_cast hs
  have hh : (realM (A + (S*M) • B)).det ≠ 0 := by
    rw [hu, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hp.ne') hn
  have ht := arith_volume A B hh
  rw [hx, rank_smul_of_mem_nonZeroDivisors X (mem_nonZeroDivisors_of_ne_zero hp.ne'),
    hu, Matrix.det_smul, abs_mul, abs_of_pos (pow_pos hp _)] at ht
  exact ht

end TensorCuts.MatrixBound

end
