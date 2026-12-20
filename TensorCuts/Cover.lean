module

public import TensorCuts.Boost

/-!
# Covering half the query set by simultaneous address translations

A good translation is obtained by double counting. No regularity of
the set of correctly listed queries is required.
-/

@[expose] public section

namespace TensorCuts.Shortlist

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def covered (H T : Finset G) := univ.filter fun x => ∃ t ∈ T, x+t ∈ H

theorem fresh_shift (H C : Finset G) (h : 2*C.card < Fintype.card G) :
    ∃ t : G, H.card ≤ 2 * #((univ \ C).filter fun x => x+t ∈ H) := by
  let D := univ \ C
  have hd : Fintype.card G ≤ 2*D.card := by
    rw [show D = univ \ C from rfl, card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  have he (x : G) : (∑ t, if x+t ∈ H then 1 else 0 : ℕ) = H.card := by
    have hs : (∑ t, if x+t ∈ H then 1 else 0 : ℕ) =
        ∑ y, if y ∈ H then 1 else 0 :=
      Equiv.sum_comp (Equiv.addLeft x) (fun y => if y ∈ H then 1 else 0)
    rw [hs, sum_boole]
    simp
  have hb : (∑ _t : G, H.card) ≤ ∑ t, 2 * #(D.filter fun x => x+t ∈ H) := by
    calc
      _ = Fintype.card G * H.card := by simp
      _ ≤ 2*D.card*H.card := Nat.mul_le_mul_right H.card hd
      _ = 2*∑ x ∈ D, ∑ t, if x+t ∈ H then 1 else 0 := by simp [he, mul_assoc]
      _ = _ := by rw [sum_comm, mul_sum]; simp [sum_boole]
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty hb
  exact ⟨t,ht⟩

theorem hit_cover (H : Finset G) (r : ℕ) :
    ∃ T : Finset G, T.card ≤ r ∧
      min (Fintype.card G) (r * H.card) ≤ 2*(covered H T).card := by
  induction r with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨T,ht,hc⟩ := ih
    by_cases hn : Fintype.card G ≤ 2*(covered H T).card
    · exact ⟨T,by omega,(min_le_left _ _).trans hn⟩
    obtain ⟨t,hg⟩ := fresh_shift H (covered H T) (by omega)
    let D := (univ \ covered H T).filter fun x => x+t ∈ H
    have he : Disjoint (covered H T) D := by
      rw [disjoint_left]
      intro x hx hd
      exact (mem_sdiff.mp (mem_filter.mp hd).1).2 hx
    have hsub : covered H T ∪ D ⊆ covered H (insert t T) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hx with h|h
      · obtain ⟨s,hs,hx⟩ := (mem_filter.mp h).2
        exact ⟨s, mem_insert_of_mem hs,hx⟩
      · exact ⟨t,mem_insert_self _ _,(mem_filter.mp h).2⟩
    have hl := card_le_card hsub
    rw [card_union_of_disjoint he] at hl
    have hb : #D * 2 ≥ H.card := by rw [mul_comm]; exact hg
    refine ⟨insert t T, (card_insert_le _ _).trans (by omega), ?_⟩
    rw [Nat.succ_mul]
    omega

theorem half_cover (H : Finset G) {r : ℕ} (h : Fintype.card G ≤ r*H.card) :
    ∃ T : Finset G, T.card ≤ r ∧ Fintype.card G ≤ 2*(covered H T).card := by
  obtain ⟨T,ht,hc⟩ := hit_cover H r
  exact ⟨T,ht,by rwa [min_eq_left h] at hc⟩

end TensorCuts.Shortlist
