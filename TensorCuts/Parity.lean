module

public import TensorCuts.Fold
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

/-!
# Exact rank of integer lifts of the inner-product parity mask

Small nonempty subsets give a factorization and index a nonzero
principal minor of every lift modulo 2^h. Weights carry alternating
signs. The determinant argument works over the integers.
-/

@[expose] public section

namespace TensorCuts.Filtering

open Finset Matrix

variable {A : Type} [DecidableEq A] {h : ℕ}

def oddBit (x : Finset A) : ℤ := if Odd (#x) then 1 else 0

def weight (s : Finset A) : ℤ :=
  if s = ∅ then 0 else (-2 : ℤ) ^ (#s - 1)

abbrev Small (A : Type) [DecidableEq A] (h : ℕ) :=
  {s : Finset A // s ≠ ∅ ∧ #s ≤ h}

omit [DecidableEq A] in
theorem oddBit_value (x : Finset A) :
    (1 : ℤ) - 2 * oddBit x = (-1 : ℤ) ^ #x := by
  rcases Nat.even_or_odd (#x) with he | ho
  · rw [he.neg_one_pow, oddBit, ite_eq_right (Nat.not_odd_iff_even.mpr he)]
    norm_num
  · rw [ho.neg_one_pow, oddBit, ite_eq_left ho]
    norm_num

theorem expansion (x : Finset A) :
    ∑ s ∈ x.powerset, weight s = oddBit x := by
  have h (s : Finset A) :
      (-2 : ℤ) ^ #s = (if s = ∅ then 1 else 0) - 2 * weight s := by
    by_cases he : s = ∅
    · simp [he, weight]
    · have hm : 0 < #s := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      simp only [weight, ite_eq_right he]
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      ring
  have he := sum_pow_mul_eq_add_pow (-2 : ℤ) 1 x
  simp only [one_pow, mul_one, h, sum_sub_distrib, ← mul_sum] at he
  rw [show (-2 : ℤ) + 1 = -1 by norm_num, ← oddBit_value] at he
  have h1 : (∑ s ∈ x.powerset, if s = ∅ then (1 : ℤ) else 0) = 1 := by simp
  rw [h1] at he
  omega

variable [Fintype A]

def feat (A : Type) [DecidableEq A] (h : ℕ) : Matrix (Finset A) (Small A h) ℤ :=
  Matrix.of fun x u => if u.val ⊆ x then 1 else 0

def trunc (A : Type) [DecidableEq A] [Fintype A] (h : ℕ) : Matrix (Finset A) (Finset A) ℤ :=
  (feat A h * diagonal (fun u => weight u.val)) * (feat A h)ᵀ

theorem trunc_le (h : ℕ) :
    (trunc A h).rank ≤ Fintype.card (Small A h) :=
  (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem trunc_apply (x y : Finset A) :
    trunc A h x y =
      ∑ s ∈ (x ∩ y).powerset with s ≠ ∅ ∧ #s ≤ h, weight s := by
  unfold trunc
  rw [Matrix.mul_apply]
  have hs : ∀ s : Finset A, s ∈ (univ.filter fun s : Finset A => s ≠ ∅ ∧ #s ≤ h) ↔
      s ≠ ∅ ∧ #s ≤ h := by simp
  let f (s : Finset A) := if s ⊆ x ∩ y then weight s else 0
  refine Eq.trans (b := ∑ s : Small A h, f s.val) ?_ ?_
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_diagonal, transpose_apply]
    simp only [feat, of_apply, f, subset_inter_iff]
    split_ifs <;> simp_all
  · rw [← sum_subtype _ hs f]
    unfold f
    rw [← sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s
    simp [and_comm]

omit [Fintype A] in
theorem weight_dvd {s : Finset A} (hs : h < #s) : (2 : ℤ)^h ∣ weight s := by
  have he : s ≠ ∅ := by intro e; simp [e] at hs
  rw [weight, ite_eq_right he, neg_pow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

theorem trunc_lift (x y : Finset A) :
    trunc A h x y ≡ oddBit (x ∩ y) [ZMOD (2 : ℤ)^h] := by
  rw [trunc_apply, ← expansion, Int.modEq_iff_dvd]
  let p (s : Finset A) := s ≠ ∅ ∧ #s ≤ h
  have hs := sum_filter_add_sum_filter_not (x ∩ y).powerset p weight
  change _ ∣ _ - ∑ s ∈ (x ∩ y).powerset with p s, weight s
  rw [← hs, add_sub_cancel_left]
  refine dvd_sum fun s hs => ?_
  have hn := (mem_filter.mp hs).2
  by_cases h0 : s = ∅
  · simp [weight, h0]
  · exact weight_dvd (lt_of_not_ge fun hl => hn ⟨h0,hl⟩)

def zeta (A : Type) [DecidableEq A] (h : ℕ) : Matrix (Small A h) (Small A h) ℤ :=
  (feat A h).submatrix Subtype.val id

theorem zeta_unit (h : ℕ) : (zeta A h).det = 1 := by
  rw [Matrix.det_apply', sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [zeta, feat]
  intro σ _ hn
  have hex : ∃ i : Small A h, ¬ i.val ⊆ (σ i).val := by
    by_contra! hsub
    have hc (i : Small A h) (_ : i ∈ univ) : #i.val ≤ #(σ i).val :=
      card_le_card (hsub i)
    have hh := (sum_eq_sum_iff_of_le hc).mp (Equiv.sum_comp σ (fun i : Small A h => #i.val)).symm
    apply hn
    ext1 i
    exact Subtype.ext (eq_of_subset_of_card_le (hsub i) (hh i (mem_univ i)).ge).symm
  obtain ⟨i, hi⟩ := hex
  rw [prod_eq_zero (mem_univ i) (by simp [zeta, feat, hi]), mul_zero]

theorem minor_exact (x y : Small A h) :
    oddBit (x.val ∩ y.val) =
      (zeta A h * diagonal (fun s : Small A h => weight s.val) * (zeta A h)ᵀ) x y := by
  have he : trunc A h x.val y.val = oddBit (x.val ∩ y.val) := by
    rw [trunc_apply, ← expansion]
    refine sum_subset (filter_subset _ _) ?_
    intro s hs hn
    have hle : #s ≤ h :=
      (card_le_card ((mem_powerset.mp hs).trans inter_subset_left)).trans x.property.2
    have he : s = ∅ := by by_contra ne; exact hn (mem_filter.mpr ⟨hs, ne, hle⟩)
    simp [he, weight]
  rw [← he]
  simp only [trunc, Matrix.mul_apply, zeta, transpose_apply, submatrix_apply, id_eq]

theorem odd_det {I : Type} [Fintype I] [DecidableEq I]
    (Z N : Matrix I I ℤ) (hz : Z.det = 1) : (Z + (2 : ℤ) • N).det ≠ 0 := by
  let f := Int.castRingHom (ZMod 2)
  have hm : f.mapMatrix (Z + (2 : ℤ) • N) = f.mapMatrix Z := by
    ext i j
    change ((Z i j + 2 * N i j : ℤ) : ZMod 2) = ((Z i j : ℤ) : ZMod 2)
    simp [show (2 : ZMod 2) = 0 by decide]
  intro he
  have h1 := congrArg f he
  rw [f.map_det, hm, ← f.map_det, hz, map_one, map_zero] at h1
  exact one_ne_zero h1

/-- If each diagonal weight divides half the error modulus, an
arbitrary congruent integral lift has nonzero determinant. -/
theorem lifted_det {I : Type} [Fintype I] [DecidableEq I]
    (Z B : Matrix I I ℤ) (w : I → ℤ) (a : ℤ)
    (hz : Z.det = 1) (hw : ∀ i, w i ≠ 0) (ha : ∀ i, 2 * w i ∣ a)
    (hB : ∀ i j, (Z * diagonal w * Zᵀ) i j ≡ B i j [ZMOD a]) : B.det ≠ 0 := by
  choose N hN using fun i j => (hB i j).dvd
  let E := Matrix.of N
  have he : B = Z * diagonal w * Zᵀ + a • E := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (sub_eq_iff_eq_add'.mp (hN i j))
  have he' : Z⁻¹ * B = diagonal w * Zᵀ + a • (Z⁻¹ * E) := by
    rw [he, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonsing_inv_mul Z (by rw [hz]; exact isUnit_one), Matrix.one_mul, Matrix.mul_smul]
  choose r hr using ha
  let N' : Matrix I I ℤ := Matrix.of fun i j => r i * (Z⁻¹ * E) i j
  have ht : Z⁻¹ * B = diagonal w * (Zᵀ + (2 : ℤ) • N') := by
    rw [he', Matrix.mul_add]
    congr 1
    ext i j
    rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.smul_apply, smul_eq_mul, hr i]
    simp only [N', of_apply]
    ring
  have hleft : (Z⁻¹ * B).det ≠ 0 := by
    rw [ht, det_mul, det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hw i)
      (odd_det Zᵀ N' (by rw [det_transpose, hz]))
  rw [det_mul] at hleft
  exact right_ne_zero_of_mul hleft

theorem principal_nonzero (B : Matrix (Finset A) (Finset A) ℤ)
    (hb : ∀ x y, B x y ≡ oddBit (x ∩ y) [ZMOD (2 : ℤ)^h]) :
    (B.submatrix (fun u : Small A h => u.val) (fun u : Small A h => u.val)).det ≠ 0 := by
  refine lifted_det (zeta A h) _ (fun s => weight s.val) (2^h) (zeta_unit h) ?_ ?_ ?_
  · intro s
    rw [weight, ite_eq_right s.property.1]
    exact pow_ne_zero _ (by norm_num)
  · intro s
    rw [weight, ite_eq_right s.property.1, neg_pow]
    have h0 := card_pos.mpr (nonempty_iff_ne_empty.mpr s.property.1)
    have h1 : 2 * (2 : ℤ) ^ (#s.val - 1) ∣ (2 : ℤ)^h := by
      rw [← pow_succ', Nat.sub_add_cancel h0]
      exact pow_dvd_pow _ s.property.2
    rcases neg_one_pow_eq_or ℤ (#s.val - 1) with he | he
    · simpa only [he, one_mul] using h1
    · rw [he, neg_one_mul, mul_neg, neg_dvd]
      exact h1
  · intro x y
    rw [← minor_exact]
    exact (hb _ _).symm

theorem lower (B : Matrix (Finset A) (Finset A) ℤ)
    (hb : ∀ x y, B x y ≡ oddBit (x ∩ y) [ZMOD (2 : ℤ)^h]) :
    Fintype.card (Small A h) ≤ B.rank := by
  rw [← rank_of_det_ne_zero (principal_nonzero B hb)]
  exact rank_submatrix_le _ _ _

theorem optimal (A : Type) [Fintype A] [DecidableEq A] (h : ℕ) :
    (trunc A h).rank = Fintype.card (Small A h) :=
  le_antisymm (trunc_le h) (lower _ trunc_lift)

theorem small_card (A : Type) [DecidableEq A] [Fintype A] (h : ℕ) :
    Fintype.card (Small A h) = ∑ j ∈ Icc 1 h, (Fintype.card A).choose j := by
  have he := sum_card_fiberwise_eq_card_filter (univ : Finset A).powerset
    (Icc 1 h) Finset.card
  unfold Small
  rw [Fintype.card_subtype]
  simp only [← powersetCard_eq_filter, card_powersetCard, card_univ] at he
  rw [he]
  congr 1
  ext s
  simp only [mem_filter, mem_powerset, subset_univ, mem_Icc, mem_univ, true_and]
  rw [← nonempty_iff_ne_empty, ← card_pos]
  omega

theorem real_lower (B : Matrix (Finset A) (Finset A) ℤ)
    (hb : ∀ x y, B x y ≡ oddBit (x ∩ y) [ZMOD (2 : ℤ)^h]) :
    (∑ j ∈ Icc 1 h, (Fintype.card A).choose j) ≤ ((Int.castRingHom ℝ).mapMatrix B).rank := by
  let i := fun u : Small A h => u.val
  have he : (((Int.castRingHom ℝ).mapMatrix B).submatrix i i).det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix (B.submatrix i i)).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr (principal_nonzero B hb)
  rw [← small_card, ← rank_of_det_ne_zero he]
  exact rank_submatrix_le _ _ _

theorem real_optimal (A : Type) [Fintype A] [DecidableEq A] (h : ℕ) :
    ((Int.castRingHom ℝ).mapMatrix (trunc A h)).rank =
      ∑ j ∈ Icc 1 h, (Fintype.card A).choose j := by
  refine le_antisymm ?_ (real_lower _ trunc_lift)
  rw [← small_card, trunc, RingHom.mapMatrix_apply, Matrix.map_mul]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

end TensorCuts.Filtering

end
