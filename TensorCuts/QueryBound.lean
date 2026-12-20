module

public import TensorCuts.TwoErrors

/-!
# Rank converses for correlated queries

The fixed-field test applies under an arbitrary query law with
bounded cell weights. The crossed-bank test charges the real
rank of an integer lift of the query mask.
-/

@[expose] public section

namespace TensorCuts.MatrixBound

open Finset Matrix Real
open TensorCuts.Filtering

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
variable {b q : ℕ} {a : ℝ}

noncomputable def fraction (a : ℝ) := (1 - a^2) * (1 - log (1+a) / log 2)

omit [Fintype I] [DecidableEq I] in
def Legal (b q : ℕ) (X U : Table I) : Prop :=
  ∀ i j k l, OnGrid (2^b) (X i j k l) ∧ Read (2^q) (X i j k l) (U i j k l)

noncomputable def slice (S : Finset I) (i : I) (X : Table I) : Matrix S S ℝ :=
  Matrix.of fun j l => X i j.val i l.val

omit [DecidableEq I] [Fintype I] in
theorem slice_rank (S : Finset I) (i : I) (A B : Factors I J) (C D : Factors I K) :
    (slice S i (score A B C D)).rank ≤ Fintype.card J + Fintype.card K := by
  let L : Matrix S (J ⊕ K) ℝ := Matrix.of fun j => Sum.elim (A i j.val) (D j.val i)
  let R : Matrix (J ⊕ K) S ℝ := Matrix.of fun u l =>
    Sum.elim (B i l.val) (C i l.val) u
  have he : slice S i (score A B C D) = L * R := by
    ext j l
    simp only [slice, score, Matrix.mul_apply, Fintype.sum_sum_type, L, R, of_apply,
      Sum.elim_inl, Sum.elim_inr]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [he, ← Fintype.card_sum]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem slice_error (S : Finset I) (i : I) (U : Table I)
    (hs : ∀ j ∈ S, Filtering.row U i j ≤ a^2) :
    mass (1 - slice S i U) ≤ a^2 * Fintype.card S := by
  classical
  refine le_trans (b := ∑ _ : S, a^2) (sum_le_sum fun j _ => ?_) (by simp [mul_comm])
  have ht (l : S) : ((1 - slice S i U) j l)^2 =
      (U i j.val i l.val - wanted i j.val i l.val)^2 := by
    simp only [Matrix.sub_apply, Matrix.one_apply, slice, of_apply, wanted, true_and,
      ← Subtype.ext_iff]
    ring
  simp_rw [ht]
  refine le_trans ?_ (hs j.val j.property)
  unfold Filtering.row
  refine le_trans ?_ (single_le_sum
    (f := fun k => ∑ l, (U i j.val k l - wanted i j.val k l)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  rw [← Finset.sum_image (f := fun l => (U i j.val i l - wanted i j.val i l)^2)
    (show Function.Injective (fun l : S => l.val) from Subtype.val_injective).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem slice_bound (S : Finset I) (i : I) (A B : Factors I J)
    (C D : Factors I K) (U : Table I) (hq : 1 ≤ q)
    (h : Legal b q (score A B C D) U) (ha : 0 ≤ a) (hlt : a ≤ 1)
    (hs : ∀ j ∈ S, Filtering.row U i j ≤ a^2) :
    fraction a * S.card ≤
      (Fintype.card J + (Fintype.card K : ℝ)) * (1 + (b : ℝ)/q) := by
  have hr : Register (2^b) (2^q) (slice S i (score A B C D)) (slice S i U) :=
    ⟨fun j l => (h i j.val i l.val).1, fun j l => (h i j.val i l.val).2⟩
  have hx := normalized hq hr ha hlt (slice_error S i U hs)
  rw [Fintype.card_coe] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast slice_rank S i A B C D)
    (by positivity))

theorem row_nn (U : Table I) (i j : I) : 0 ≤ Filtering.row U i j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- Cell weights can be d² times the probability of the query.
No factorization, mask or independence of these weights is assumed. -/
theorem diffuse (A B : Factors I J) (C D : Factors I K) (U : Table I)
    (hq : 1 ≤ q) (h : Legal b q (score A B C D) U)
    (ha : 0 ≤ a) (hlt : a < 1) (weights : I → I → ℝ) {cap : ℝ} (hc : 0 ≤ cap)
    (hw : ∀ i j, 0 ≤ weights i j ∧ weights i j ≤ cap) :
    fraction a * (∑ i, ∑ j, weights i j * (a^2 - Filtering.row U i j)) ≤
      (Fintype.card I : ℝ) * (cap * a^2 * ((Fintype.card J + (Fintype.card K : ℝ)) *
        (1 + (b : ℝ)/q))) := by
  classical
  have hf : 0 ≤ fraction a := (fraction_pos ha hlt).le
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ _ : I, cap * a^2 * ((Fintype.card J + (Fintype.card K : ℝ)) *
      (1 + (b : ℝ)/q))) (sum_le_sum fun i _ => ?_) (by simp)
  let S := univ.filter fun j => Filtering.row U i j ≤ a^2
  have hs : ∀ j ∈ S, Filtering.row U i j ≤ a^2 := fun j hj => (mem_filter.mp hj).2
  have h1 : (∑ j, weights i j * (a^2 - Filtering.row U i j)) ≤
      (S.card : ℝ) * (cap * a^2) := by
    have he : (S.card : ℝ) * (cap * a^2) =
        ∑ j, if j ∈ S then cap*a^2 else 0 := by simp
    rw [he]
    refine sum_le_sum fun j _ => ?_
    obtain ⟨hw1,hw2⟩ := hw i j
    split
    next hj =>
      exact mul_le_mul hw2 (sub_le_self _ (row_nn U i j)) (sub_nonneg.mpr (hs j hj)) hc
    next hj =>
      have he : a^2 ≤ Filtering.row U i j := le_of_not_ge fun e =>
        hj (mem_filter.mpr ⟨mem_univ j,e⟩)
      exact mul_nonpos_of_nonneg_of_nonpos hw1 (sub_nonpos.mpr he)
  refine le_trans (mul_le_mul_of_nonneg_left h1 hf) ?_
  rw [← mul_assoc, mul_comm (fraction a * _)]
  exact mul_le_mul_of_nonneg_left (slice_bound S i A B C D U hq h ha hlt.le hs)
    (by positivity)


noncomputable def cross (U : Table I) : Matrix (I × I) (I × I) ℝ :=
  Matrix.of fun p r => U p.1 r.2 r.1 p.2

omit [DecidableEq I] in
theorem cross_rank [IsEmpty J] (A B : Factors I J) (C D : Factors I K) :
    (cross (score A B C D)).rank ≤ Fintype.card K := by
  let L : Matrix (I × I) K ℝ := Matrix.of fun p => C p.1 p.2
  let R : Matrix K (I × I) ℝ := Matrix.of fun u r => D r.2 r.1 u
  have he : cross (score A B C D) = L * R := by
    ext p r
    simp [cross, score, L, R, Matrix.mul_apply]
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem cross_error (U : Table I) :
    mass (1 - cross U) = ∑ i, ∑ j, Filtering.row U i j := by
  simp only [mass, Fintype.sum_prod_type, Filtering.row, Matrix.sub_apply,
    Matrix.one_apply, cross, Matrix.of_apply, Prod.mk.injEq, wanted]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [eq_comm (a := l) (b := j)]
  ring

theorem cross_gain (U : Table I) :
    (Fintype.card (I × I) : ℝ) - mass (1 - cross U) =
      ∑ i, ∑ j, (1 - Filtering.row U i j) := by
  rw [cross_error, Fintype.card_prod]
  simp [sum_sub_distrib]

theorem cross_bound [IsEmpty J] (A B : Factors I J) (C D : Factors I K)
    (U : Table I) (hq : 1 ≤ q) (h : Legal b q (score A B C D) U)
    (ha : 0 ≤ a) (hlt : a ≤ 1)
    (hs : (1 - a^2) * (Fintype.card I : ℝ)^2 ≤
      ∑ i, ∑ j, (1 - Filtering.row U i j)) :
    fraction a * (Fintype.card I : ℝ)^2 ≤
      Fintype.card K * (1 + (b : ℝ)/q) := by
  have hr : Register (2^b) (2^q) (cross (score A B C D)) (cross U) :=
    ⟨fun p r => (h p.1 r.2 r.1 p.2).1, fun p r => (h p.1 r.2 r.1 p.2).2⟩
  have hc : (Fintype.card (I × I) : ℝ) = (Fintype.card I : ℝ)^2 := by
    simp [sq]
  rw [← cross_gain, ← hc] at hs
  have hh := normalized hq hr ha hlt (by nlinarith only [hs])
  rw [hc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cross_rank A B C D)
    (by positivity))

/-- Screen the input before the crossed flattening. The grid costs b bits
even if the desired error is specified only on the retained queries. -/
theorem masked_bound [IsEmpty J] (A B : Factors I J) (C D : Factors I K)
    (U : Table I) (hq : 1 ≤ q) (h : Legal b q (score A B C D) U)
    (W E : Matrix I I ℤ) (he : ∀ i j, E i j = 0 ∨ E i j = 1)
    (hw : ∀ i j, W i j ≡ E i j [ZMOD 2^b * 2^q])
    (ha : 0 ≤ a) (hlt : a ≤ 1)
    (hs : (1 - a^2) * (Fintype.card I : ℝ)^2 ≤
      ∑ i, ∑ j, E i j * (1 - Filtering.row U i j)) :
    fraction a * (Fintype.card I : ℝ)^2 ≤
      (Fintype.card K : ℝ) * ((Int.castRingHom ℝ).mapMatrix W).rank * (1 + (b : ℝ)/q) := by
  obtain ⟨A', C', D', hh⟩ := screen (S := 2^b) (M := 2^q) W E hw A B C D U
    (fun i j k l => (h i j k l).1) (fun i j k l => (h i j k l).2)
  rw [← gain_screen U E he] at hs
  simpa using cross_bound A' B C' D' (masked E U) hq (b := b) hh ha hlt hs

end TensorCuts.MatrixBound

end
