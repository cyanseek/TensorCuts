module

public import TensorCuts.Balance

/-!
# Turning overlapping row selections into a packing

If label i selects s_i+1 rows and demands strictly more than s_i
units of capacity, each connected component uses exactly one extra
row. A maximal set with at most one extra row can be removed at
each induction step, avoiding an explicit graph construction.
-/
@[expose] public section

namespace TensorCuts.Signals
open Finset

variable {A H : Type} [DecidableEq H]

/-- A packing indexed by natural numbers less than k. Outside S
the assignment has no obligations. -/
def Packs (S : Finset A) (a : A → ℝ) (f : A → ℕ) (k : ℕ) : Prop :=
  (∀ i ∈ S, f i < k) ∧ ∀ j, ∑ i ∈ S, (if f i = j then a i else 0) ≤ 1

/-- In a family of row choices that supports the prescribed demands,
there is a nonempty group whose rows are disjoint from every
remaining choice and which uses at most one extra row. -/
private theorem component [DecidableEq A] {T : A → Finset H} {s : A → ℕ}
    (sizes : ∀ i, (T i).card = s i + 1) (S : Finset A) (hn : S.Nonempty) :
    ∃ U : Finset A, U ⊆ S ∧ U.Nonempty ∧
      (U.biUnion T).card ≤ (∑ i ∈ U, s i) + 1 ∧
      Disjoint (U.biUnion T) ((S \ U).biUnion T) := by
  let family := S.powerset.filter fun U => (U.biUnion T).card ≤ (∑ i ∈ U, s i) + 1
  obtain ⟨i, hi⟩ := hn
  have single : {i} ∈ family := by simp [family, hi, sizes]
  obtain ⟨U, hu, hmax⟩ := exists_max_image family Finset.card ⟨_, single⟩
  obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
  have hsub := mem_powerset.mp hu1
  have hpos : U.Nonempty := card_pos.mp (by simpa using hmax _ single)
  refine ⟨U, hsub, hpos, hu2, disjoint_left.mpr ?_⟩
  intro h hh hr
  obtain ⟨j, hj, hhj⟩ := mem_biUnion.mp hr
  obtain ⟨hjS, hjU⟩ := mem_sdiff.mp hj
  have both : 0 < (T j ∩ U.biUnion T).card := card_pos.mpr ⟨h, mem_inter.mpr ⟨hhj, hh⟩⟩
  have bigger : insert j U ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hjS hsub), ?_⟩
    rw [biUnion_insert, sum_insert hjU]
    have count := card_union_add_card_inter (T j) (U.biUnion T)
    rw [sizes j] at count
    omega
  have bad := hmax _ bigger
  rw [card_insert_of_notMem hjU] at bad
  omega


private theorem add_component [DecidableEq A] {S U : Finset A} {a : A → ℝ}
    {k : ℕ} {f : A → ℕ} (hsub : U ⊆ S)
    (prior : Packs (S \ U) a f k) (new : ∑ i ∈ U, a i ≤ 1) :
    Packs S a (fun i => if i ∈ U then k else f i) (k+1) := by
  constructor
  · intro i hi
    by_cases hiU : i ∈ U
    · simp [hiU]
    · simp only [ite_eq_right hiU]
      exact Nat.lt_succ_of_lt (prior.1 i (mem_sdiff.mpr ⟨hi, hiU⟩))
  · intro j
    rw [← sum_sdiff hsub]
    by_cases hj : k = j
    · subst j
      have hzero : ∑ i ∈ S \ U, (if (if i ∈ U then k else f i) = k then a i else 0) = 0 := by
        apply sum_eq_zero
        intro i hi
        simp [(mem_sdiff.mp hi).2, (prior.1 i hi).ne]
      rw [hzero, zero_add]
      refine le_trans (le_of_eq (sum_congr rfl ?_)) new
      intro i hi
      simp [hi]
    · have hzero : ∑ i ∈ U, (if (if i ∈ U then k else f i) = j then a i else 0) = 0 := by
        apply sum_eq_zero
        intro i hi
        simp [hi, hj]
      rw [hzero, add_zero]
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (prior.2 j)
      intro i hi
      simp [(mem_sdiff.mp hi).2]

/-- The demands a_i can be packed into as many unit bins as there are
selected rows in excess of the integral parts s_i. -/
theorem packing_of_selections {T : A → Finset H} {s : A → ℕ} {a : A → ℝ}
    (sizes : ∀ i, (T i).card = s i + 1) (ha : ∀ i, 0 < a i)
    (capacity : ∀ U : Finset A, ((∑ i ∈ U, s i : ℕ) : ℝ) + ∑ i ∈ U, a i ≤
      ((U.biUnion T).card : ℝ))
    (S : Finset A) :
    ∃ (k : ℕ) (f : A → ℕ), k + ∑ i ∈ S, s i ≤ (S.biUnion T).card ∧ Packs S a f k := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl | hn
    · exact ⟨0, fun _ => 0, by simp, by simp [Packs]⟩
    obtain ⟨U, sub, nonempty, upper, separate⟩ := component sizes S hn
    have lower : (∑ i ∈ U, s i) < (U.biUnion T).card := by
      have pos : 0 < ∑ i ∈ U, a i := sum_pos (fun i _ => ha i) nonempty
      exact_mod_cast (lt_of_lt_of_le (lt_add_of_pos_right _ pos) (capacity U))
    have mass : ∑ i ∈ U, a i ≤ 1 := by
      have u : ((U.biUnion T).card : ℝ) ≤ ((∑ i ∈ U, s i : ℕ) : ℝ) + 1 := by
        exact_mod_cast upper
      linarith only [u, capacity U]
    obtain ⟨k, f, prev, bins⟩ := ih (S \ U) (sdiff_ssubset sub nonempty)
    refine ⟨k+1, _, ?_, add_component sub bins mass⟩
    have decomp : (U.biUnion T) ∪ ((S \ U).biUnion T) = S.biUnion T := by
      ext h
      simp only [mem_union, mem_biUnion, mem_sdiff]
      constructor
      · rintro (⟨i, hi, hhi⟩ | ⟨i, hi, hhi⟩)
        · exact ⟨i, sub hi, hhi⟩
        · exact ⟨i, hi.1, hhi⟩
      · rintro ⟨i, hi, hhi⟩
        by_cases ihU : i ∈ U
        · exact Or.inl ⟨i, ihU, hhi⟩
        · exact Or.inr ⟨i, ⟨hi, ihU⟩, hhi⟩
    rw [← decomp, card_union_of_disjoint separate, ← sum_sdiff sub]
    omega

end TensorCuts.Signals

end
