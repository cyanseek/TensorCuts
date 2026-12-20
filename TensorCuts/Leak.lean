module

public import TensorCuts.Transport

/-!
# A matching criterion for near-uniform row sums

Slots T have unit mass spread over inputs X. Total mass is exact.
A boundary estimate for mass leaving every neighborhood absorbs
the possible excess caused by small row errors.
-/

@[expose] public section

namespace TensorCuts.Repetition

open Finset

variable {T X : Type} [Fintype T] [Fintype X] [DecidableEq T] [DecidableEq X]
variable {w : T → X → ℝ} {ε γ : ℝ}

omit [DecidableEq T] in
theorem excess (same : Fintype.card T = Fintype.card X)
    (total : ∀ t, ∑ x, w t x = 1)
    (close : ∀ x, |(∑ t, w t x) - 1| ≤ ε) (A : Finset X) :
    ∑ x ∈ A, ∑ t, w t x ≤ (#A : ℝ) + ε * min (#A : ℝ) (#Aᶜ : ℝ) := by
  have ha : ∑ x ∈ A, ∑ t, w t x ≤ ∑ _ ∈ A, (1+ε) :=
    sum_le_sum fun x _ => by linarith [(abs_le.mp (close x)).2]
  have hb : ∑ _ ∈ Aᶜ, (1-ε) ≤ ∑ x ∈ Aᶜ, ∑ t, w t x :=
    sum_le_sum fun x _ => by linarith [(abs_le.mp (close x)).1]
  have h : (∑ x ∈ A, ∑ t, w t x) + (∑ x ∈ Aᶜ, ∑ t, w t x) =
      (#A : ℝ) + (#Aᶜ : ℝ) := by
    rw [sum_add_sum_compl, sum_comm, ← Nat.cast_add, card_add_card_compl]
    simp [total, same]
  simp only [sum_const, nsmul_eq_mul] at ha hb
  rcases le_total (#A : ℝ) (#Aᶜ : ℝ) with l | l
  · rw [min_eq_left l]; linarith
  · rw [min_eq_right l]; linarith

theorem matching_of_boundary (R : T → X → Prop) [DecidableRel R]
    (same : Fintype.card T = Fintype.card X) (nn : ∀ t x, 0 ≤ w t x)
    (edge : ∀ t x, w t x ≠ 0 → R t x)
    (total : ∀ t, ∑ x, w t x = 1)
    (close : ∀ x, |(∑ t, w t x) - 1| ≤ ε)
    (boundary : ∀ S : Finset T, ∀ A : Finset X, A = univ.filter (fun x => ∃ t ∈ S, R t x) →
      ∃ B : Finset X, B ⊆ A ∧ ε * min (#A : ℝ) (#Aᶜ : ℝ) ≤ #B*γ ∧
        ∀ x ∈ B, γ ≤ ∑ t ∈ Sᶜ, w t x) :
    ∃ f, Function.Injective f ∧ ∀ t, R t (f t) := by
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
  intro S
  let A := univ.filter (fun x => ∃ t ∈ S, R t x)
  obtain ⟨B, sub, count, leak⟩ := boundary S A rfl
  have h1 : (#S : ℝ) = ∑ x ∈ A, ∑ t ∈ S, w t x := by
    rw [sum_comm]
    have eq (t) (ht : t ∈ S) : ∑ x ∈ A, w t x = 1 := by
      exact (sum_filter_of_ne fun x _ hn => ⟨t, ht, edge t x hn⟩).trans (total t)
    rw [sum_congr rfl eq]
    simp
  have h2 : (#B : ℝ)*γ ≤ ∑ x ∈ A, ∑ t ∈ Sᶜ, w t x := by
    calc
      _ = ∑ _ ∈ B, γ := by simp
      _ ≤ ∑ x ∈ B, ∑ t ∈ Sᶜ, w t x := sum_le_sum leak
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun x _ _ =>
        sum_nonneg fun t _ => nn t x
  have h3 := excess same total close A
  have split : (∑ x ∈ A, ∑ t ∈ S, w t x) + (∑ x ∈ A, ∑ t ∈ Sᶜ, w t x) =
      ∑ x ∈ A, ∑ t, w t x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_add_sum_compl S (fun t => w t x)
  have : (#S : ℝ) ≤ #A := by linarith
  exact_mod_cast this

omit [DecidableEq T] in
/-- If every ordered crossing pair is encoded by a boundary point, an
auxiliary tag and a word, this translates the encoding into the estimate
needed by the matching criterion. -/
theorem crossing_bound {D : Type} [Fintype D] {A B : Finset X}
    (code : A × (Aᶜ : Finset X) → B × D × X) (one : Function.Injective code)
    (he : 0 ≤ ε) (hg : 2 * ε * (Fintype.card D : ℝ) ≤ γ) :
    ε * min (#A : ℝ) (#Aᶜ : ℝ) ≤ #B*γ := by
  have count := Fintype.card_le_of_injective code one
  simp only [Fintype.card_prod, Fintype.card_coe] at count
  have c : (#A : ℝ) * (#Aᶜ : ℝ) ≤ (#B : ℝ) * ((Fintype.card D : ℝ)*Fintype.card X) := by
    exact_mod_cast count
  have total : (#A : ℝ) + (#Aᶜ : ℝ) = Fintype.card X := by
    rw [← Nat.cast_add, card_add_card_compl]
  have h : min (#A : ℝ) (#Aᶜ : ℝ) ≤ 2 * #B * (Fintype.card D : ℝ) := by
    by_cases hz : Fintype.card X = 0
    · rw [hz, Nat.cast_zero] at total
      exact (min_le_left _ _).trans (by
        have hl : (#A : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (#Aᶜ)]
        exact hl.trans (by positivity))
    apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card X : ℝ) by positivity)
    calc
      _ ≤ 2*((#A : ℝ) * (#Aᶜ : ℝ)) := by
        rw [← total]
        rcases le_total (#A : ℝ) (#Aᶜ : ℝ) with l | l
        · rw [min_eq_left l]
          nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (#A) : 0 ≤ (#A : ℝ))]
        · rw [min_eq_right l]
          nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (#Aᶜ) : 0 ≤ (#Aᶜ : ℝ))]
      _ ≤ _ := by linarith
  calc
    _ ≤ ε * (2*(#B : ℝ)*Fintype.card D) := mul_le_mul_of_nonneg_left h he
    _ = (#B : ℝ)*(2 * ε * (Fintype.card D : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

end TensorCuts.Repetition

end
