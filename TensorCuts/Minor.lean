module

public import TensorCuts.Screen
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A full minor and a cost for missing directions

Extract independent rows and columns over the reals. The orthogonal
projection onto the column space is built from a full-column-rank
submatrix. An exact trace decomposition then gives the rank penalty.
-/

@[expose] public section

namespace TensorCuts.MatrixBound

open Finset Matrix

variable {I J : Type} [Fintype I] [Fintype J] {s : ℕ}

theorem columns (A : Matrix I J ℝ) (h : A.rank = s) :
    ∃ f : Fin s → J, Function.Injective f ∧ (A.submatrix id f).rank = s ∧
      (A.submatrix id f).mulVecLin.range = A.mulVecLin.range := by
  classical
  obtain ⟨U, a, ha, he, hl⟩ := exists_linearIndependent' ℝ A.col
  let : Finite U := Finite.of_injective a ha
  let := Fintype.ofFinite U
  let G := A.submatrix id a
  have hh : G.rank = A.rank := by
    rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (A.col ∘ a))) = _
    rw [he]
  have hu : Fintype.card U = s := by
    have h1 : LinearIndependent ℝ Gᵀ.row := hl
    have h2 := h1.rank_matrix
    rw [rank_transpose, hh, h] at h2
    exact h2.symm
  let e := (Fintype.equivFinOfCardEq hu).symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_, ?_⟩
  · change (G.submatrix (Equiv.refl I) e).rank = s
    rw [Matrix.rank_submatrix, hh, h]
  · rw [range_mulVecLin, range_mulVecLin]
    change Submodule.span ℝ (Set.range ((A.col ∘ a) ∘ e)) = _
    rw [EquivLike.range_comp, he]

theorem full_det {A : Matrix I I ℝ} [DecidableEq I] (h : A.rank = Fintype.card I) :
    A.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det A).mp (mulVec_surjective_iff_isUnit.mp
    (mulVec_surjective_iff_rank_eq_card.mpr h))).ne_zero

theorem full_minor (A : Matrix I J ℝ) (h : A.rank = s) :
    ∃ (r : Fin s → I) (c : Fin s → J), Function.Injective r ∧ Function.Injective c ∧
      (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c,hc,he,_⟩ := columns A h
  obtain ⟨r,hr,hf,_⟩ := columns (A.submatrix id c)ᵀ ((rank_transpose _).trans he)
  refine ⟨r,c,hr,hc,full_det ?_⟩
  rw [← rank_transpose, Fintype.card_fin]
  exact hf

theorem projector (A : Matrix I J ℝ) :
    ∃ P : Matrix I I ℝ, Pᵀ = P ∧ P * P = P ∧ P * A = A ∧ P.trace = A.rank := by
  classical
  obtain ⟨f,_,hr,he⟩ := columns A rfl
  let B := A.submatrix id f
  let G := Bᵀ * B
  have hg : IsUnit G.det := isUnit_iff_ne_zero.mpr (full_det (by
    rw [Fintype.card_fin, show G = Bᵀ * B from rfl, rank_transpose_mul_self]
    exact hr))
  let L := G⁻¹ * Bᵀ
  have hl : L * B = 1 := by
    dsimp only [L]
    rw [Matrix.mul_assoc]
    exact nonsing_inv_mul G hg
  let P := B * L
  have hb : P * B = B := by
    dsimp only [P]
    rw [Matrix.mul_assoc, hl, Matrix.mul_one]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · have hg' : Gᵀ = G := by simp [G]
    simp only [P, L, transpose_mul, transpose_nonsing_inv, hg', transpose_transpose,
      Matrix.mul_assoc]
  · change P * (B * L) = P
    rw [← Matrix.mul_assoc, hb]
  · apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec]
    have hmem : A *ᵥ v ∈ B.mulVecLin.range := by
      rw [show B = A.submatrix id f from rfl, he]
      exact ⟨v, rfl⟩
    obtain ⟨u,hu⟩ := hmem
    rw [mulVecLin_apply] at hu
    rw [← hu, mulVec_mulVec, hb]
  · change (B * L).trace = _
    rw [trace_mul_comm, hl, trace_one, Fintype.card_fin]

noncomputable def mass (A : Matrix I J ℝ) : ℝ := ∑ i, ∑ j, (A i j)^2

theorem mass_nn (A : Matrix I J ℝ) : 0 ≤ mass A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem mass_trace (A : Matrix I J ℝ) : mass A = (A * Aᵀ).trace := by
  simp [mass, Matrix.trace, Matrix.mul_apply, sq]

variable [DecidableEq I]

theorem residual (A : Matrix I I ℝ) :
    ∃ P : Matrix I I ℝ, mass P = A.rank ∧
      mass (1 - A) = mass (P - A) + ((Fintype.card I : ℝ) - A.rank) := by
  obtain ⟨P, ht, hp, ha, htr⟩ := projector A
  have hat : Aᵀ * P = Aᵀ := by simpa [ht] using congrArg Matrix.transpose ha
  have h : mass (1 - A) = mass (P - A) + ((Fintype.card I : ℝ) - A.rank) := by
    rw [mass_trace, mass_trace]
    simp only [transpose_sub, transpose_one, ht, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hp, trace_sub, trace_one, htr]
    rw [trace_mul_comm P Aᵀ, hat, trace_transpose, trace_mul_comm A P, ha]
    ring
  exact ⟨P, by rw [mass_trace, ht, hp, htr], h⟩

theorem rank_penalty (A : Matrix I I ℝ) :
    (Fintype.card I : ℝ) - A.rank ≤ mass (1 - A) := by
  obtain ⟨P, _, h⟩ := residual A
  linarith [mass_nn (P - A)]

omit [DecidableEq I] in
theorem mass_add (A B : Matrix I J ℝ) (a : ℝ) :
    a * mass A ≤ (1+a) * (a * mass B + mass (B-A)) := by
  simp only [mass, mul_sum, ← sum_add_distrib, Matrix.sub_apply]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  nlinarith only [sq_nonneg (a * B i j + (B i j - A i j))]

theorem mass_rank (A : Matrix I I ℝ) {a : ℝ} (ha : 0 ≤ a) (hlt : a ≤ 1)
    (hb : mass (1 - A) ≤ a^2 * Fintype.card I) :
    mass A ≤ (1+a)^2 * A.rank := by
  obtain ⟨P, hp, he⟩ := residual A
  have hdim : (A.rank : ℝ) ≤ Fintype.card I := by exact_mod_cast A.rank_le_card_width
  have hm : mass (P-A) ≤ a^2 * A.rank := by
    have h2 : 0 ≤ 1 - a^2 := by nlinarith
    nlinarith only [hb, he, mul_nonneg h2 (sub_nonneg.mpr hdim)]
  rcases ha.eq_or_lt with h0 | ha
  · rw [← h0] at hm ⊢
    have hz : mass (P-A) = 0 := by nlinarith [mass_nn (P-A)]
    have hpa : P = A := by
      ext i j
      have h := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i =>
        ∑ j, ((P-A) i j)^2) (by intros; exact sum_nonneg fun _ _ => sq_nonneg _)).mp hz
      have heq := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun j => ((P-A) i j)^2)
        (by intros; exact sq_nonneg _)).mp (h i (mem_univ _)) j (mem_univ _)
      simpa [sub_eq_zero] using heq
    rw [hpa] at hp
    simp [hp]
  · apply le_of_mul_le_mul_left _ ha
    refine le_trans (mass_add A P a) ?_
    rw [hp]
    nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+a by linarith)]

omit [DecidableEq I] in
theorem mass_submatrix {U V : Type} [Fintype U] [Fintype V]
    (A : Matrix I J ℝ) {r : U → I} {c : V → J}
    (hr : Function.Injective r) (hc : Function.Injective c) :
    mass (A.submatrix r c) ≤ mass A := by
  classical
  unfold mass
  simp only [Matrix.submatrix_apply]
  refine le_trans (b := ∑ i, ∑ j, (A (r i) j)^2) (sum_le_sum fun i _ => ?_) ?_
  · rw [← sum_image (f := fun j => (A (r i) j)^2) hc.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  · rw [← sum_image (f := fun i => ∑ j, (A i j)^2) hr.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _

end TensorCuts.MatrixBound

end
