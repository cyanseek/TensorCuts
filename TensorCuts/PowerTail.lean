module

public import TensorCuts.Balance

/-!
# Detecting concentrated columns by their power sums

When entries lie in [0,1] with sum s+a+b, a large enough power sum
forces the largest s+1 entries to have mass at least s+a. This is the
direction of the majorization test needed for uniform public signals.
-/
@[expose] public section

namespace TensorCuts.Signals
open Finset

private def remainder (q : ℕ) (x y : ℝ) : ℝ :=
  y^(q+1) + (q+1 : ℝ)*x^q*(x-y) - x^(q+1)

private theorem remainder_succ (q : ℕ) (x y : ℝ) :
    remainder (q+1) x y =
      y * remainder q x y + (q+1 : ℝ)*x^q*(x-y)^2 := by
  simp only [remainder, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem remainder_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (q : ℕ) :
    0 ≤ remainder q x y := by
  induction q with
  | zero => simp [remainder]
  | succ q ih =>
    rw [remainder_succ]
    exact add_nonneg (mul_nonneg hy ih) (mul_nonneg (by positivity) (sq_nonneg _))

theorem power_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (q : ℕ) :
    x^(q+1) ≤ y^(q+1) + (q+1 : ℝ)*x^q*(x-y) :=
  sub_nonneg.mp (remainder_nonneg hx hy q)

theorem power_tangent_strict {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hne : x ≠ y)
    {q : ℕ} (hq : 0 < q) :
    x^(q+1) < y^(q+1) + (q+1 : ℝ)*x^q*(x-y) := by
  apply sub_pos.mp
  change 0 < remainder q x y
  cases q with
  | zero => exact absurd hq (lt_irrefl _)
  | succ q =>
    rw [remainder_succ]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hy (remainder_nonneg hx.le hy q))
      (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))

variable {H : Type}

/-- If the tail has mass M and every entry is at most z, its power sum
is at most M times the q-th power of min(M,z). -/
theorem tail_cap {u : H → ℝ} {R : Finset H} {z : ℝ}
    (hu : ∀ i, 0 ≤ u i) (upper : ∀ i ∈ R, u i ≤ z) (q : ℕ) :
    ∑ i ∈ R, (u i)^(q+1) ≤ (min (∑ i ∈ R, u i) z)^q * ∑ i ∈ R, u i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu i)
    (le_min (single_le_sum (fun j _ => hu j) hi) (upper i hi)) q) (hu i)


private theorem tail_tangent {M z b : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ b)
    (hM : b ≤ M) (q : ℕ) :
    (min M z)^q * M ≤ b^(q+1) + (q+1 : ℝ)*z^q*(M-b) := by
  let t := min M z
  have ht : 0 ≤ t := le_min (hb.trans hM) hz
  have htM : t ≤ M := min_le_left _ _
  have htz : t ≤ z := min_le_right _ _
  have h₁ := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (pow_nonneg ht q))
    (sub_nonneg.mpr htM)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htz q) (by positivity : (0 : ℝ) ≤ q+1))
    (sub_nonneg.mpr hM)
  change t^q * M ≤ _
  have h₃ := power_tangent ht hb q
  rw [pow_succ t] at h₃
  linarith only [h₁, h₂, h₃]

private theorem tail_tangent_strict {M z b : ℝ} (hz : 0 < z) (hb : 0 ≤ b)
    (hM : b < M) {q : ℕ} (hq : 0 < q) :
    (min M z)^q * M < b^(q+1) + (q+1 : ℝ)*z^q*(M-b) := by
  let t := min M z
  have ht : 0 < t := lt_min (hb.trans_lt hM) hz
  have htM : t ≤ M := min_le_left _ _
  have htz : t ≤ z := min_le_right _ _
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htz q) (by positivity : (0 : ℝ) ≤ q+1))
    (sub_nonneg.mpr hM.le)
  change t^q * M < _
  rcases htM.eq_or_lt with he | hl
  · have h₃ := power_tangent_strict ht hb (ne_of_gt (hM.trans_eq he.symm)) hq
    rw [pow_succ t] at h₃
    rw [← he] at h₂ ⊢
    linarith only [h₂, h₃]
  · have h₁ := mul_pos (mul_pos (show (0 : ℝ) < q from Nat.cast_pos.mpr hq) (pow_pos ht q))
      (sub_pos.mpr hl)
    have h₃ := power_tangent ht.le hb q
    rw [pow_succ t] at h₃
    linarith only [h₁, h₂, h₃]

private theorem head_tangent {u : H → ℝ} {T : Finset H} {z : ℝ} (hz : 0 ≤ z)
    (cap : ∀ i, u i ≤ 1) (order : ∀ i ∈ T, z ≤ u i) (q : ℕ) :
    ∑ i ∈ T, (u i)^(q+1) ≤
      (T.card : ℝ) + (q+1 : ℝ)*z^q*((∑ i ∈ T, u i) - T.card) := by
  have step (i : H) (hi : i ∈ T) :
      (u i)^(q+1) ≤ 1 + (q+1 : ℝ)*z^q*(u i-1) := by
    have hu := order i hi
    have tan := power_tangent (hz.trans hu) (show (0 : ℝ) ≤ 1 by norm_num) q
    rw [one_pow] at tan
    exact tan.trans (add_le_add (le_refl _) (mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hu q) (by positivity))
      (sub_nonpos.mpr (cap i))))
  refine (sum_le_sum step).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
  simp


variable [Fintype H]

/-- Select a prescribed number of largest entries, resolving ties arbitrarily. -/
theorem top_entries (u : H → ℝ) {s : ℕ} (le : s ≤ Fintype.card H) :
    ∃ T : Finset H, T.card = s ∧ ∀ i ∈ T, ∀ j ∉ T, u j ≤ u i := by
  classical
  induction s with
  | zero => exact ⟨∅, card_empty, by simp⟩
  | succ s ih =>
    obtain ⟨S, hS, ho⟩ := ih (Nat.le_of_succ_le le)
    have hn : (univ \ S).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hS]
      omega
    obtain ⟨i, hi, hm⟩ := exists_max_image _ u hn
    have hiS := (mem_sdiff.mp hi).2
    refine ⟨insert i S, by rw [card_insert_of_notMem hiS, hS], ?_⟩
    intro j hj k hk
    have hkS : k ∉ S := fun h => hk (mem_insert_of_mem h)
    rcases mem_insert.mp hj with rfl | hj
    · exact hm k (mem_sdiff.mpr ⟨mem_univ _, hkS⟩)
    · exact ho j hj k hkS

/-- A common choice of s+1 rows works for both the weak and strict
forms of the power-sum bound. -/
theorem concentrated_rows {u : H → ℝ} {s q : ℕ} {a b : ℝ}
    (hu : ∀ i, 0 ≤ u i) (cap : ∀ i, u i ≤ 1)
    (ha : 0 < a) (hb : 0 ≤ b) (hq : 0 < q)
    (total : ∑ i, u i = (s : ℝ) + a + b) :
    ∃ U : Finset H, U.card = s+1 ∧
      ((s : ℝ) + a^(q+1) + b^(q+1) ≤ ∑ i, (u i)^(q+1) →
        (s : ℝ) + a ≤ ∑ i ∈ U, u i) ∧
      ((s : ℝ) + a^(q+1) + b^(q+1) < ∑ i, (u i)^(q+1) →
        (s : ℝ) + a < ∑ i ∈ U, u i) := by
  classical
  have card : s < Fintype.card H := by
    have ht : ∑ i, u i ≤ (Fintype.card H : ℝ) := by
      simpa using sum_le_sum (s := univ) (fun i _ => cap i)
    exact_mod_cast (by linarith : (s : ℝ) < Fintype.card H)
  obtain ⟨T, ht, order⟩ := top_entries u card.le
  have hn : (univ \ T).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ht]
    omega
  obtain ⟨j, hj, hm⟩ := exists_max_image _ u hn
  have hjT := (mem_sdiff.mp hj).2
  let U := insert j T
  let R := univ \ U
  have orderR (i : H) (hi : i ∈ R) : u i ≤ u j := by
    have hiU := (mem_sdiff.mp hi).2
    exact hm i (mem_sdiff.mpr ⟨mem_univ _, fun h => hiU (mem_insert_of_mem h)⟩)
  have hhead := head_tangent (hu j) cap (T := T) (fun i hi => order i hi j hjT) q
  rw [ht] at hhead
  have hmiddle := power_tangent (hu j) ha.le q
  have htail := tail_cap hu orderR q
  have mass : (∑ i ∈ R, u i) + (∑ i ∈ U, u i) = (s : ℝ) + a + b :=
    (sum_sdiff (subset_univ U)).trans total
  have hmU : ∑ i ∈ U, u i = u j + ∑ i ∈ T, u i := sum_insert hjT
  have powers : (∑ i ∈ R, (u i)^(q+1)) + ((u j)^(q+1) + ∑ i ∈ T, (u i)^(q+1)) =
      ∑ i, (u i)^(q+1) := by
    rw [← sum_insert (f := fun i => (u i)^(q+1)) hjT]
    exact sum_sdiff (subset_univ U)
  have shift := congrArg (fun x => (q+1 : ℝ) * (u j)^q * x) mass
  rw [hmU] at shift
  refine ⟨U, by rw [show U = insert j T from rfl, card_insert_of_notMem hjT, ht], ?_, ?_⟩
  · intro high
    by_contra! low
    have larger : b < ∑ i ∈ R, u i := by linarith only [mass, low]
    have zpos : 0 < u j := by
      by_contra! hnz
      have bad : ∑ i ∈ R, u i ≤ 0 := sum_nonpos fun i hi => (orderR i hi).trans hnz
      exact (hb.trans_lt larger).not_ge bad
    have strict := tail_tangent_strict zpos hb larger hq
    linarith only [powers, high, hhead, hmiddle, htail, strict, shift]
  · intro high
    by_contra! low
    have larger : b ≤ ∑ i ∈ R, u i := by linarith only [mass, low]
    have weak := tail_tangent (hu j) hb larger q
    linarith only [powers, high, hhead, hmiddle, htail, weak, shift]

end TensorCuts.Signals

end
