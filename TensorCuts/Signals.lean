module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Ring

/-!
# Finite shared signals and worst-label agreement

There is one distinguished agent and one further agent for each j : J.
The public signal takes values in H. Every agent has the same output law p,
but their conditional laws may differ. Given the signal the outputs are
independent. The diagonal is therefore a sum of nonnegative products.

`agreement_iff_packing` converts an optimization over these mixtures into a
partition problem on the labels. All probabilities are real numbers.
-/
@[expose] public section

namespace TensorCuts.Signals
open Finset

variable {A H J : Type} [Fintype A] [Fintype H] [Fintype J]

/-- A probability distribution on a finite type. -/
def Law (p : A → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The factors of a conditionally independent joint policy. -/
structure Policy (A H J : Type) where
  weight : H → ℝ
  first : H → A → ℝ
  rest : H → J → A → ℝ

/-- Both signal probabilities and every local law are normalized,
and all unconditional one-agent marginals equal p. -/
structure Valid (P : Policy A H J) (p : A → ℝ) : Prop where
  signal : Law P.weight
  firstLaw : ∀ h, Law (P.first h)
  restLaw : ∀ h j, Law (P.rest h j)
  firstMarginal : ∀ i, ∑ h, P.weight h * P.first h i = p i
  restMarginal : ∀ j i, ∑ h, P.weight h * P.rest h j i = p i

/-- Probability that every output is i. -/
def diagonal (P : Policy A H J) (i : A) : ℝ :=
  ∑ h, P.weight h * P.first h i * ∏ j, P.rest h j i

/-- Every label must beat its independent probability by a factor of
at least (1/C)^|J|. The division-free form also works at tiny probabilities. -/
def Guarantee (P : Policy A H J) (p : A → ℝ) (C : ℝ) : Prop :=
  ∀ i, p i * (p i) ^ Fintype.card J ≤ C ^ Fintype.card J * diagonal P i

noncomputable def average (P : Policy A H J) (h : H) (i : A) : ℝ :=
  (∑ j, P.rest h j i) / Fintype.card J

theorem average_law [Nonempty J] {P : Policy A H J} {p : A → ℝ}
    (v : Valid P p) (h : H) : Law (average P h) := by
  constructor
  · intro i
    exact div_nonneg (sum_nonneg fun j _ => (v.restLaw h j).1 i) (by positivity)
  · unfold average
    rw [← sum_div, sum_comm]
    simp only [(v.restLaw h _).2, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem product_bound [Nonempty J] {P : Policy A H J} {p : A → ℝ}
    (v : Valid P p) (h : H) (i : A) :
    (∏ j, P.rest h j i) ≤ (average P h i) ^ Fintype.card J := by
  have pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hn (j : J) : 0 ≤ P.rest h j i := (v.restLaw h j).1 i
  rw [← Real.rpow_natCast]
  apply (Real.rpow_inv_le_iff_of_pos (prod_nonneg (s := univ) (fun j _ => hn j))
    ((average_law v h).1 i) pos).mp
  simpa [average] using Real.geom_mean_le_arith_mean univ (fun _ : J => 1)
    (fun j => P.rest h j i) (fun _ _ => zero_le_one)
    (by simpa using pos) (fun j _ => hn j)

/-- Pick the signal maximizing the average probability assigned to i by
the other agents. Even an asymmetric policy must pay this much for i. -/
theorem witness [Nonempty H] [Nonempty J] {P : Policy A H J} {p : A → ℝ}
    {C : ℝ} (hp : ∀ i, 0 < p i) (hc : 0 < C)
    (v : Valid P p) (good : Guarantee P p C) (i : A) :
    ∃ h, p i ≤ C * average P h i := by
  obtain ⟨h, _, hm⟩ := exists_max_image univ (fun k => average P k i) univ_nonempty
  refine ⟨h, ?_⟩
  have bd : diagonal P i ≤ p i * average P h i ^ Fintype.card J := by
    calc
      _ ≤ ∑ k, P.weight k * P.first k i * average P h i ^ Fintype.card J := by
        apply sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (v.signal.1 k) ((v.firstLaw k).1 i))
        exact (product_bound v k i).trans
          (pow_le_pow_left₀ ((average_law v k).1 i) (hm k hk) _)
      _ = _ := by rw [← sum_mul, v.firstMarginal]
  apply le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α := J))
    (mul_nonneg hc.le ((average_law v h).1 i))
  apply (mul_le_mul_iff_right₀ (hp i)).mp
  refine (good i).trans ((mul_le_mul_of_nonneg_left bd (pow_nonneg hc.le _)).trans_eq ?_)
  rw [mul_pow]
  ring

variable [DecidableEq H]

/-- Probability mass placed on one signal value by an assignment f. -/
def load (p : A → ℝ) (f : A → H) (h : H) : ℝ :=
  ∑ i ∈ univ.filter (fun i => f i = h), p i

theorem packing_of_agreement [Nonempty H] [Nonempty J] {P : Policy A H J}
    {p : A → ℝ} {C : ℝ} (hp : ∀ i, 0 < p i) (hc : 0 < C)
    (v : Valid P p) (good : Guarantee P p C) :
    ∃ f : A → H, ∀ h, load p f h ≤ C := by
  choose f hf using witness hp hc v good
  refine ⟨f, fun h => ?_⟩
  unfold load
  calc
    _ ≤ ∑ i ∈ univ.filter (fun i => f i = h), C * average P h i := by
      apply sum_le_sum
      intro i hi
      rw [← (mem_filter.mp hi).2]
      exact hf i
    _ ≤ ∑ i, C * average P h i :=
      sum_le_univ_sum_of_nonneg fun i => mul_nonneg hc.le ((average_law v h).1 i)
    _ = _ := by rw [← mul_sum, (average_law v h).2, mul_one]

/-- The agents resample p within the indicated class. For an unused
signal value we set a valid default law, which has weight zero. -/
noncomputable def withinGroup (p : A → ℝ) (f : A → H) (h : H) (i : A) : ℝ :=
  if load p f h = 0 then p i
  else if f i = h then p i / load p f h else 0

noncomputable def grouped (p : A → ℝ) (f : A → H) : Policy A H J where
  weight := load p f
  first := withinGroup p f
  rest h _ := withinGroup p f h

omit [Fintype H] in
theorem load_positive {p : A → ℝ} (hp : ∀ i, 0 < p i) (f : A → H) (i : A) :
    0 < load p f (f i) :=
  (hp i).trans_le (single_le_sum (f := p) (fun j _ => (hp j).le)
    (mem_filter.mpr ⟨mem_univ _, rfl⟩))

omit [Fintype H] in
theorem within_law {p : A → ℝ} (hp : Law p) (f : A → H) (h : H) :
    Law (withinGroup p f h) := by
  by_cases hz : load p f h = 0
  · simpa [withinGroup, hz, Law] using hp
  have hn : 0 ≤ load p f h := sum_nonneg fun i _ => hp.1 i
  constructor
  · intro i
    simp only [withinGroup, ite_eq_right hz]
    split
    · exact div_nonneg (hp.1 i) hn
    · exact le_rfl
  · simp only [withinGroup, ite_eq_right hz]
    rw [← sum_filter, ← sum_div]
    exact div_self hz

omit [Fintype H] in
theorem contribution {p : A → ℝ} (hp : ∀ i, 0 < p i) (f : A → H) (h : H) (i : A) :
    load p f h * withinGroup p f h i = if f i = h then p i else 0 := by
  by_cases hi : f i = h
  · subst h
    have hn := (load_positive hp f i).ne'
    simp [withinGroup, hn, mul_div_cancel₀]
  · by_cases hz : load p f h = 0 <;> simp [withinGroup, hz, hi]

omit [Fintype J] in
theorem grouped_valid {p : A → ℝ} (hp : ∀ i, 0 < p i) (total : ∑ i, p i = 1)
    (f : A → H) : Valid (grouped (J := J) p f) p := by
  have law : Law p := ⟨fun i => (hp i).le, total⟩
  have hm (i : A) : ∑ h, load p f h * withinGroup p f h i = p i := by
    simp_rw [contribution hp]
    simp
  exact ⟨⟨fun _ => sum_nonneg (fun i _ => (hp i).le),
    (sum_fiberwise univ f p).trans total⟩, within_law law f,
    fun h _ => within_law law f h, hm, fun _ => hm⟩

theorem grouped_diagonal {p : A → ℝ} (hp : ∀ i, 0 < p i) (f : A → H) (i : A) :
    diagonal (grouped (J := J) p f) i =
      p i * (p i / load p f (f i)) ^ Fintype.card J := by
  simp only [diagonal, grouped, contribution hp, ite_mul, zero_mul, prod_const, card_univ]
  rw [Fintype.sum_ite_eq]
  simp [withinGroup, (load_positive hp f i).ne']

/-- Feasibility with any stochastic policy is exactly equivalent to
packing the label masses into |H| bins of capacity C. -/
theorem agreement_iff_packing [Nonempty H] [Nonempty J] {p : A → ℝ} {C : ℝ}
    (hp : ∀ i, 0 < p i) (total : ∑ i, p i = 1) (hc : 0 < C) :
    (∃ P : Policy A H J, Valid P p ∧ Guarantee P p C) ↔
    ∃ f : A → H, ∀ h, load p f h ≤ C := by
  constructor
  · rintro ⟨P, v, g⟩
    exact packing_of_agreement hp hc v g
  · rintro ⟨f, hf⟩
    refine ⟨grouped p f, grouped_valid hp total f, ?_⟩
    intro i
    rw [grouped_diagonal hp]
    have h := div_le_div_of_nonneg_left (hp i).le (load_positive hp f i) (hf (f i))
    have hl : p i ≤ C * (p i / load p f (f i)) := by
      simpa only [mul_div_cancel₀ _ hc.ne'] using mul_le_mul_of_nonneg_left h hc.le
    have hpow := pow_le_pow_left₀ (hp i).le hl (Fintype.card J)
    rw [mul_pow] at hpow
    exact (mul_le_mul_of_nonneg_left hpow (hp i).le).trans_eq (by ring)

end TensorCuts.Signals

end
