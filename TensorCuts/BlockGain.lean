module

public import TensorCuts.Tangent
public import TensorCuts.QueryBound

/-!
# A bound for every subset of the first query field

The flattening on a set of queries uses one rank per ordinary channel
and at most t² per crossed channel when t first labels occur. Translating
a fixed set of labels gives the mean bound with no sampling assumptions.
-/

@[expose] public section

namespace TensorCuts.MatrixBound

open Finset Matrix Real
open TensorCuts.Filtering

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
variable {b q : ℕ}

noncomputable def cut (S : Finset (I × I)) (U : Table I) : Matrix S S ℝ :=
  Matrix.of fun p z => U p.val.1 p.val.2 z.val.1 z.val.2

omit [Fintype I] in
theorem cut_rank (T : Finset I) (S : Finset (I × I)) (hs : ∀ p ∈ S, p.1 ∈ T)
    (A B : Factors I J) (C D : Factors I K) :
    (cut S (score A B C D)).rank ≤ Fintype.card J + Fintype.card K * T.card^2 := by
  let code (p : S) : T := ⟨p.val.1, hs _ p.property⟩
  let L : Matrix S (J ⊕ K × T × T) ℝ := Matrix.of fun p =>
    Sum.elim (A p.val.1 p.val.2) (fun u =>
      if u.2.1 = code p then D p.val.2 u.2.2.val u.1 else 0)
  let R : Matrix (J ⊕ K × T × T) S ℝ := Matrix.of fun u z =>
    Sum.elim (B z.val.1 z.val.2) (fun w =>
      if w.2.2 = code z then C w.2.1.val z.val.2 w.1 else 0) u
  have he : cut S (score A B C D) = L * R := by
    ext p z
    simp [cut, score, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      L, R, ite_mul, mul_ite, code]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  have hl := (rank_mul_le_left L R).trans (rank_le_card_width _)
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, sq] using hl

theorem cut_error (S : Finset (I × I)) (U : Table I) (p : S) :
    (∑ z, ((1 - cut S U) p z)^2) ≤ Filtering.row U p.val.1 p.val.2 := by
  let f (z : I × I) := (U p.val.1 p.val.2 z.1 z.2 - wanted p.val.1 p.val.2 z.1 z.2)^2
  have he (z : S) : ((1 - cut S U) p z)^2 = f z.val := by
    have hd : (p = z) ↔ (p.val.1 = z.val.1 ∧ p.val.2 = z.val.2) := by
      rw [Subtype.ext_iff, Prod.ext_iff]
    simp only [Matrix.sub_apply, Matrix.one_apply, cut, Matrix.of_apply, f, wanted, hd]
    ring
  simp_rw [he]
  rw [← Finset.sum_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl) f]
  have hh : (∑ z ∈ S, f z) ≤ ∑ z, f z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [Fintype.sum_prod_type] at hh
  exact hh

theorem cut_gain (S : Finset (I × I)) (U : Table I) :
    (∑ p ∈ S, (1 - Filtering.row U p.1 p.2)) ≤ gain (cut S U) := by
  unfold gain mass
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, Fintype.card_coe]
  refine sub_le_sub_left ?_ _
  rw [Finset.sum_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl)]
  exact sum_le_sum fun p _ => cut_error S U p


/-- No hypothesis on the errors outside S or on the density of S. -/
theorem subset_gain (T : Finset I) (S : Finset (I × I)) (hs : ∀ p ∈ S, p.1 ∈ T)
    (A B : Factors I J) (C D : Factors I K) (U : Table I)
    (hq : 1 ≤ q) (h : Legal b q (score A B C D) U) :
    charge q * (∑ p ∈ S, (1 - Filtering.row U p.1 p.2)) ≤
      budget b q * (Fintype.card J + (Fintype.card K : ℝ) * T.card^2) := by
  have hh : Register (2^b) (2^q) (cut S (score A B C D)) (cut S U) :=
    ⟨fun p z => (h p.val.1 p.val.2 z.val.1 z.val.2).1,
     fun p z => (h p.val.1 p.val.2 z.val.1 z.val.2).2⟩
  have hr : ((cut S (score A B C D)).rank : ℝ) ≤
      Fintype.card J + (Fintype.card K : ℝ) * T.card^2 :=
    by exact_mod_cast cut_rank T S hs A B C D
  exact (mul_le_mul_of_nonneg_left (cut_gain S U) (charge_pos hq).le).trans
    ((bit_gain hq hh).trans (mul_le_mul_of_nonneg_left hr (budget_nn b q)))

/-- Retain precisely the improving queries among the selected labels. -/
theorem block_gain (T : Finset I) (A B : Factors I J) (C D : Factors I K)
    (U : Table I) (hq : 1 ≤ q) (h : Legal b q (score A B C D) U)
    (weights : I → I → ℝ) {cap : ℝ} (hc : 0 ≤ cap)
    (hw : ∀ i j, 0 ≤ weights i j ∧ weights i j ≤ cap) :
    charge q * (∑ i ∈ T, ∑ j, weights i j * (1 - Filtering.row U i j)) ≤
      cap * (budget b q * (Fintype.card J + (Fintype.card K : ℝ) * T.card^2)) := by
  classical
  let Dm := T ×ˢ (univ : Finset I)
  let S := Dm.filter fun p => Filtering.row U p.1 p.2 ≤ 1
  have hs (p) (hp : p ∈ S) : p.1 ∈ T :=
    (mem_product.mp (mem_filter.mp hp).1).1
  have he : (∑ i ∈ T, ∑ j, weights i j * (1 - Filtering.row U i j)) ≤
      cap * (∑ p ∈ S, (1 - Filtering.row U p.1 p.2)) := by
    rw [← sum_product (f := fun p => weights p.1 p.2 * (1 - Filtering.row U p.1 p.2))]
    unfold S
    rw [Finset.sum_filter, mul_sum]
    refine sum_le_sum fun p _ => ?_
    obtain ⟨h1,h2⟩ := hw p.1 p.2
    split
    next hg => exact mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hg)
    next hg =>
      rw [mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr (le_of_not_ge hg))
  refine (mul_le_mul_of_nonneg_left he (charge_pos hq).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (subset_gain T S hs A B C D U hq h) hc

omit [DecidableEq I] in
theorem mean_over_translates (f : I → ℝ) {t : ℕ} (ht : t ≤ Fintype.card I)
    {c : ℝ} (h : ∀ T : Finset I, T.card = t → (∑ i ∈ T, f i) ≤ c) :
    (t : ℝ) * (∑ i, f i) ≤ Fintype.card I * c := by
  classical
  by_cases hd : Fintype.card I = 0
  · have hz : t = 0 := by omega
    simp [hd,hz]
  let _ : NeZero (Fintype.card I) := ⟨hd⟩
  let L := Fin (Fintype.card I)
  let e := (Fintype.equivFin I).symm
  obtain ⟨T,_,he⟩ := Finset.exists_subset_card_eq (s := (univ : Finset L)) (n := t)
    (by simpa [L] using ht)
  have hs (z : L) : (∑ x ∈ T, f (e (z + x))) ≤ c := by
    let g := (Equiv.addLeft z).trans e
    have hh := h (T.map g.toEmbedding) (by simpa using he)
    rw [Finset.sum_map] at hh
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) hh
    rfl
  have ha (x : L) : (∑ z, f (e (z+x))) = ∑ i, f i :=
    Equiv.sum_comp ((Equiv.addRight x).trans e) f
  have hsum := sum_le_sum (s := univ) (fun z _ => hs z)
  rw [sum_comm] at hsum
  simpa only [ha, sum_const, nsmul_eq_mul, he, card_univ, Fintype.card_fin, L] using hsum


/-- A one-parameter family for an arbitrary bounded joint query law. Use
weights equal to d² times the query probabilities. -/
theorem weighted_gain (A B : Factors I J) (C D : Factors I K) (U : Table I)
    (hq : 1 ≤ q) (h : Legal b q (score A B C D) U)
    (weights : I → I → ℝ) {cap : ℝ} (hc : 0 ≤ cap)
    (hw : ∀ i j, 0 ≤ weights i j ∧ weights i j ≤ cap)
    {t : ℕ} (ht : t ≤ Fintype.card I) :
    (t : ℝ) * (charge q * (∑ i, ∑ j, weights i j * (1 - Filtering.row U i j))) ≤
      Fintype.card I * (cap * (budget b q * (Fintype.card J + (Fintype.card K : ℝ) * t^2))) := by
  rw [Finset.mul_sum]
  apply mean_over_translates _ ht
  intro T he
  rw [← Finset.mul_sum, ← he]
  exact block_gain T A B C D U hq h weights hc hw

theorem crossed_gain [IsEmpty J] (A B : Factors I J) (C D : Factors I K)
    (U : Table I) (hq : 1 ≤ q) (h : Legal b q (score A B C D) U) :
    charge q * (∑ i, ∑ j, (1 - Filtering.row U i j)) ≤
      budget b q * Fintype.card K := by
  have hr : Register (2^b) (2^q) (cross (score A B C D)) (cross U) :=
    ⟨fun p r => (h p.1 r.2 r.1 p.2).1, fun p r => (h p.1 r.2 r.1 p.2).2⟩
  rw [← cross_gain]
  exact (bit_gain hq hr).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast cross_rank A B C D) (budget_nn b q))

theorem screen_gain [IsEmpty J] (A B : Factors I J) (C D : Factors I K)
    (U : Table I) (hq : 1 ≤ q) (h : Legal b q (score A B C D) U)
    (W E : Matrix I I ℤ) (he : ∀ i j, E i j = 0 ∨ E i j = 1)
    (hw : ∀ i j, W i j ≡ E i j [ZMOD 2^b * 2^q]) :
    charge q * (∑ i, ∑ j, E i j * (1 - Filtering.row U i j)) ≤
      budget b q * (Fintype.card K * (((Int.castRingHom ℝ).mapMatrix W).rank : ℝ)) := by
  obtain ⟨A', C', D', hh⟩ := screen (S := 2^b) (M := 2^q) W E hw A B C D U
    (fun i j k l => (h i j k l).1) (fun i j k l => (h i j k l).2)
  rw [← gain_screen U E he]
  simpa using crossed_gain A' B C' D' (masked E U) hq (b := b) hh

end TensorCuts.MatrixBound

end
