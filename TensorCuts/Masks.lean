module

public import TensorCuts.Signals

/-!
# Agreement with different action masks for each agent

Only the intersection of the masks matters for the optimal worst
relative agreement. Agents may use different stochastic laws, and
only positive-probability signals impose execution constraints.
-/

@[expose] public section

namespace TensorCuts.Signals

open Finset

variable {A H J : Type} [Fintype A] [Fintype H] [Fintype J]

/-- Availability for the first agent and all other agents. -/
structure Masks (A H J : Type) where
  first : H → A → Prop
  rest : H → J → A → Prop

def Common (M : Masks A H J) (h : H) (i : A) : Prop :=
  M.first h i ∧ ∀ j, M.rest h j i

def Respects (M : Masks A H J) (P : Policy A H J) : Prop :=
  ∀ h, P.weight h ≠ 0 →
    (∀ i, P.first h i ≠ 0 → M.first h i) ∧
    (∀ j i, P.rest h j i ≠ 0 → M.rest h j i)

omit [Fintype A] [Fintype H] in
private theorem agree_on_support {M : Masks A H J} {P : Policy A H J}
    (ok : Respects M P) {h : H} {i : A}
    (nz : P.weight h * P.first h i * (∏ j, P.rest h j i) ≠ 0) :
    Common M h i := by
  have active : P.weight h ≠ 0 := fun e => nz (by rw [e, zero_mul, zero_mul])
  have first : P.first h i ≠ 0 := fun e => nz (by rw [e, mul_zero, zero_mul])
  refine ⟨(ok h active).1 i first, fun j => (ok h active).2 j i ?_⟩
  intro e
  exact nz (by rw [prod_eq_zero (mem_univ j) e, mul_zero])

theorem common_witness [Nonempty J] {M : Masks A H J} {P : Policy A H J}
    {p : A → ℝ} {C : ℝ} (hp : ∀ i, 0 < p i) (hc : 0 < C)
    (v : Valid P p) (ok : Respects M P) (good : Guarantee P p C) (i : A) :
    ∃ h, Common M h i ∧ p i ≤ C * average P h i := by
  classical
  let S := univ.filter fun h => Common M h i
  have live : S.Nonempty := by
    by_contra none
    have zero : diagonal P i = 0 := by
      apply sum_eq_zero
      intro h hh
      by_contra nz
      exact none ⟨h, mem_filter.mpr ⟨hh, agree_on_support ok nz⟩⟩
    have g := good i
    rw [zero, mul_zero] at g
    exact (mul_pos (hp i) (pow_pos (hp i) _)).not_ge g
  obtain ⟨h, mem, best⟩ := exists_max_image S (fun k => average P k i) live
  refine ⟨h, (mem_filter.mp mem).2, ?_⟩
  have bd : diagonal P i ≤ p i * average P h i ^ Fintype.card J := by
    calc
      _ ≤ ∑ k, P.weight k * P.first k i * average P h i ^ Fintype.card J := by
        apply sum_le_sum
        intro k hk
        have pos := mul_nonneg (v.signal.1 k) ((v.firstLaw k).1 i)
        by_cases nz : P.weight k * P.first k i * (∏ j, P.rest k j i) = 0
        · rw [nz]
          exact mul_nonneg pos (pow_nonneg ((average_law v h).1 i) _)
        · have hk' : k ∈ S := mem_filter.mpr ⟨hk, agree_on_support ok nz⟩
          exact mul_le_mul_of_nonneg_left ((product_bound v k i).trans
            (pow_le_pow_left₀ ((average_law v k).1 i) (best k hk') _)) pos
      _ = _ := by rw [← sum_mul, v.firstMarginal]
  apply le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α := J))
    (mul_nonneg hc.le ((average_law v h).1 i))
  apply (mul_le_mul_iff_right₀ (hp i)).mp
  refine (good i).trans ((mul_le_mul_of_nonneg_left bd (pow_nonneg hc.le _)).trans_eq ?_)
  rw [mul_pow]
  ring


variable [DecidableEq H]

omit [Fintype H] [Fintype J] in
theorem respects_grouped {M : Masks A H J} {p : A → ℝ} {f : A → H}
    (allowed : ∀ i, Common M (f i) i) : Respects M (grouped p f) := by
  intro h active
  change load p f h ≠ 0 at active
  have supported (i : A) (nz : withinGroup p f h i ≠ 0) : Common M h i := by
    by_cases same : f i = h
    · rw [← same]
      exact allowed i
    · exact (nz (by simp [withinGroup, active, same])).elim
  exact ⟨fun i nz => (supported i nz).1, fun j i nz => (supported i nz).2 j⟩

/-- At every positive threshold, intersecting the action masks and
packing whole label masses is necessary and sufficient. -/
theorem masked_agreement_iff [Nonempty J] {M : Masks A H J} {p : A → ℝ} {C : ℝ}
    (hp : ∀ i, 0 < p i) (total : ∑ i, p i = 1) (hc : 0 < C) :
    (∃ P : Policy A H J, Valid P p ∧ Respects M P ∧ Guarantee P p C) ↔
    ∃ f : A → H, (∀ i, Common M (f i) i) ∧ ∀ h, load p f h ≤ C := by
  constructor
  · rintro ⟨P, v, ok, goal⟩
    choose f hf using common_witness hp hc v ok goal
    refine ⟨f, fun i => (hf i).1, fun h => ?_⟩
    unfold load
    calc
      _ ≤ ∑ i ∈ univ.filter (fun i => f i = h), C * average P h i := by
        apply sum_le_sum
        intro i hi
        rw [← (mem_filter.mp hi).2]
        exact (hf i).2
      _ ≤ ∑ i, C * average P h i :=
        sum_le_univ_sum_of_nonneg fun i => mul_nonneg hc.le ((average_law v h).1 i)
      _ = _ := by rw [← mul_sum, (average_law v h).2, mul_one]
  · rintro ⟨f, ok, hf⟩
    refine ⟨grouped p f, grouped_valid hp total f, respects_grouped ok, ?_⟩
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
