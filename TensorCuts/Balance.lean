module

public import TensorCuts.Signals
public import Mathlib.Tactic.Linarith

/-!
# Load bounds for block coordination

`LPT` records the rule of assigning a next largest label to a least
loaded group. The derivation is independent of all choices at ties.
The two parameters controlling the peak are a pointwise bound and
the number of labels above a threshold.
-/
@[expose] public section

namespace TensorCuts.Signals

open Finset

variable {A H J : Type} [DecidableEq A] [DecidableEq H]

/-- Mass assigned to h so far. -/
def partialLoad (p : A → ℝ) (s : Finset A) (f : A → H) (h : H) : ℝ :=
  ∑ i ∈ s, if f i = h then p i else 0

/-- A trace of longest-processing-time-first scheduling. -/
inductive LPT (p : A → ℝ) : Finset A → (A → H) → Prop
  | empty (f : A → H) : LPT p ∅ f
  | place {s : Finset A} {f : A → H} {i : A} {h : H}
      (fresh : i ∉ s) (prev : LPT p s f)
      (order : ∀ j ∈ s, p i ≤ p j)
      (light : ∀ k, partialLoad p s f h ≤ partialLoad p s f k) :
      LPT p (insert i s) (Function.update f i h)

variable [Fintype H] [Nonempty H]

theorem exists_lpt (p : A → ℝ) (s : Finset A) : ∃ f : A → H, LPT p s f := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with rfl | hn
    · exact ⟨fun _ => Classical.arbitrary H, .empty _⟩
    obtain ⟨i, hi, hmin⟩ := exists_min_image s p hn
    obtain ⟨f, hf⟩ := ih (s.erase i) (erase_ssubset hi)
    obtain ⟨h, _, hlight⟩ := exists_min_image univ (partialLoad p (s.erase i) f) univ_nonempty
    refine ⟨Function.update f i h, ?_⟩
    have trace := LPT.place (notMem_erase i s) hf
      (fun j hj => hmin j (mem_of_mem_erase hj)) (fun k => hlight k (mem_univ _))
    rwa [insert_erase hi] at trace

omit [Fintype H] [Nonempty H] in
theorem placed_load {p : A → ℝ} {s : Finset A} {i : A} (fresh : i ∉ s)
    (f : A → H) (h k : H) :
    partialLoad p (insert i s) (Function.update f i h) k =
      (if h = k then p i else 0) + partialLoad p s f k := by
  unfold partialLoad
  rw [sum_insert fresh, Function.update_self]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (show j ≠ i from fun he => fresh (he ▸ hj))]

omit [DecidableEq A] [Nonempty H] in
theorem min_mass {p : A → ℝ} {s : Finset A} {f : A → H} {h : H}
    (light : ∀ k, partialLoad p s f h ≤ partialLoad p s f k) :
    (Fintype.card H : ℝ) * partialLoad p s f h ≤ ∑ i ∈ s, p i := by
  calc
    _ = ∑ _ : H, partialLoad p s f h := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ k, partialLoad p s f k := sum_le_sum fun k _ => light k
    _ = _ := by
      unfold partialLoad
      rw [sum_comm]
      simp

omit [DecidableEq A] [Nonempty H] in
theorem min_mass_of_small {p : A → ℝ} {s : Finset A} {f : A → H} {h : H}
    (light : ∀ k, partialLoad p s f h ≤ partialLoad p s f k)
    (small : s.card < Fintype.card H) : partialLoad p s f h ≤ 0 := by
  have lt : (s.image f).card < (univ : Finset H).card := by
    rw [card_univ]
    exact lt_of_le_of_lt card_image_le small
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card lt
  refine (light k).trans_eq (sum_eq_zero fun i hi => ite_eq_right ?_)
  exact fun eq => hk (mem_image.mpr ⟨i, hi, eq⟩)

variable [Fintype A]

/-- A deterministic bound including the (r-1)/r correction.
Here b can be the (r+1)-st largest mass, or zero when there are at
most r labels. Both sides are multiplied by r = |H|. -/
theorem LPT.bound {p : A → ℝ} {s : Finset A} {f : A → H} (trace : LPT p s f)
    {a b : ℝ} (ha : 0 ≤ a) (hp : ∀ i, 0 ≤ p i) (cap : ∀ i, p i ≤ a)
    (tail : ∀ t : Finset A, (∀ i ∈ t, b < p i) → t.card ≤ Fintype.card H) (k : H) :
    (Fintype.card H : ℝ) * partialLoad p s f k ≤
      max (Fintype.card H * a) ((∑ i, p i) + (Fintype.card H - 1 : ℝ) * b) := by
  have hr : (1 : ℝ) ≤ Fintype.card H := by
    exact_mod_cast Fintype.card_pos (α := H)
  induction trace with
  | empty f =>
    apply le_max_of_le_left
    simp only [partialLoad, sum_empty, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) ha
  | @place s f i h fresh _ order light ih =>
    rw [placed_load fresh]
    by_cases he : h = k
    · subst k
      rw [ite_eq_left rfl]
      by_cases big : b < p i
      · apply le_max_of_le_left
        have few : s.card < Fintype.card H := by
          have ht := tail (insert i s) (by
            intro j hj
            rcases mem_insert.mp hj with rfl | hj
            · exact big
            · exact big.trans_le (order j hj))
          rw [card_insert_of_notMem fresh] at ht
          exact ht
        exact mul_le_mul_of_nonneg_left
          (add_le_of_le_of_nonpos (cap i) (min_mass_of_small light few)) (Nat.cast_nonneg _)
      · apply le_max_of_le_right
        have hs : ∑ j ∈ insert i s, p j ≤ ∑ j, p j := sum_le_univ_sum_of_nonneg hp
        rw [sum_insert fresh] at hs
        have ht := mul_le_mul_of_nonneg_left (le_of_not_gt big) (sub_nonneg.mpr hr)
        linarith only [hs, ht, min_mass light]
    · rwa [ite_eq_right he, zero_add]

omit [DecidableEq A] [DecidableEq H] [Fintype H] [Nonempty H] in
/-- A second-moment certificate for the tail test. -/
theorem tail_of_squares {p : A → ℝ} {r : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (sq : ∑ i, (p i)^2 ≤ (r : ℝ) * b^2) (s : Finset A) (hs : ∀ i ∈ s, b < p i) :
    s.card ≤ r := by
  by_contra! he
  have hn : s.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) he)
  have strict : ∑ _i ∈ s, b^2 < ∑ i ∈ s, (p i)^2 :=
    sum_lt_sum_of_nonempty hn fun i hi =>
      (sq_lt_sq₀ hb (hb.trans (hs i hi).le)).mpr (hs i hi)
  rw [sum_const, nsmul_eq_mul] at strict
  have full := sum_le_univ_sum_of_nonneg (s := s) (fun i => sq_nonneg (p i))
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr he.le) (sq_nonneg b))) (strict.trans_le (full.trans sq))

/-- A relative error estimate uniform over the number of signals.
Any B dominating both the heaviest label and the mean load works. -/
theorem LPT.relative {p : A → ℝ} {f : A → H} (trace : LPT p univ f)
    {a B δ : ℝ} (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (ha : 0 ≤ a) (cap : ∀ i, p i ≤ a) (dom : a ≤ B)
    (mean : 1 ≤ (Fintype.card H : ℝ) * B) (hd : 0 ≤ δ)
    (sq : ∑ i, (p i)^2 ≤ δ^2 * a) (h : H) : load p f h ≤ (1+δ)*B := by
  have hr : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hB := ha.trans dom
  have hδB := mul_nonneg hd hB
  have hsq : ∑ i, (p i)^2 ≤ Fintype.card H * (δ*B)^2 := by
    calc
      _ ≤ δ^2 * B := sq.trans (mul_le_mul_of_nonneg_left dom (sq_nonneg _))
      _ ≤ (δ^2 * B) * (Fintype.card H * B) :=
        le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hB) mean
      _ = _ := by ring
  have peak := trace.bound ha hp cap (tail_of_squares hδB hsq) h
  rw [total] at peak
  apply le_of_mul_le_mul_left _ hr
  rw [load, sum_filter]
  refine peak.trans (max_le ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ hr.le
    linarith only [dom, hδB]
  · linarith only [mean, hδB]

variable [Fintype J] [Nonempty J]

/-- Constructive scheduling yields a stochastic guarantee for any number of agents. -/
theorem agreement_of_squares {p : A → ℝ} {a B δ : ℝ} (hp : ∀ i, 0 < p i)
    (total : ∑ i, p i = 1) (ha : 0 < a) (cap : ∀ i, p i ≤ a)
    (dom : a ≤ B) (mean : 1 ≤ (Fintype.card H : ℝ) * B) (hd : 0 ≤ δ)
    (sq : ∑ i, (p i)^2 ≤ δ^2 * a) :
    ∃ P : Policy A H J, Valid P p ∧ Guarantee P p ((1+δ)*B) := by
  have hB := ha.trans_le dom
  apply (agreement_iff_packing hp total (by positivity)).mpr
  obtain ⟨f, trace⟩ := exists_lpt (H := H) p univ
  exact ⟨f, trace.relative (fun i => (hp i).le) total ha.le cap dom mean hd sq⟩

omit [DecidableEq A] in
/-- No admissible policy can improve on both elementary obstructions. -/
theorem baseline_of_agreement {p : A → ℝ} {P : Policy A H J} {C : ℝ}
    (hp : ∀ i, 0 < p i) (total : ∑ i, p i = 1) (hc : 0 < C)
    (valid : Valid P p) (good : Guarantee P p C) :
    (∀ i, p i ≤ C) ∧ 1 ≤ Fintype.card H * C := by
  obtain ⟨f, pack⟩ := packing_of_agreement hp hc valid good
  constructor
  · intro i
    refine le_trans ?_ (pack (f i))
    exact single_le_sum (f := p) (fun j _ => (hp j).le) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
  · calc
      (1 : ℝ) = ∑ h, load p f h := ((sum_fiberwise univ f p).trans total).symm
      _ ≤ ∑ _h : H, C := sum_le_sum fun h _ => pack h
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end TensorCuts.Signals

end
