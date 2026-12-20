module

public import TensorCuts.Generators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Linarith

/-!
# Uniform hidden words and the random-address bound

The equal-width case is proved by translations, without choosing a
decoder. We count all inputs, and allow an arbitrary decoder for each
address.
-/
@[expose] public section

namespace TensorCuts.Retrieval
open Finset

/-- A translation in the kernel that can move the observed coordinate
by any amount proves a finite-sum independence identity. -/
theorem translation_sum {D V Z : Type} [AddCommGroup D] [Fintype D]
    [AddCommGroup V] [Fintype V]
    (enc : D → Z) (proj : D → V)
    (lift : ∀ v : V, ∃ u : D, ∀ x : D, enc (x+u) = enc x ∧ proj (x+u) = proj x + v)
    (score : Z → V → ℕ) :
    Fintype.card V * ∑ x, score (enc x) (proj x) =
      ∑ x, ∑ v, score (enc x) v := by
  have shift (v : V) :
      ∑ x, score (enc x) (proj x) = ∑ x, score (enc x) (proj x + v) := by
    obtain ⟨u, hu⟩ := lift v
    symm
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ ?_
    intro x
    change score (enc x) (proj x + v) = score (enc (x+u)) (proj (x+u))
    rw [(hu x).1, (hu x).2]
  calc
    _ = ∑ _ : V, ∑ x, score (enc x) (proj x) := by simp
    _ = ∑ v : V, ∑ x, score (enc x) (proj x+v) := sum_congr rfl fun v _ => shift v
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.addLeft (proj x)) (score (enc x))

variable {I K : Type} {t : ℕ}

/-- Any simultaneous changes outside a covering set can be offset
inside it while leaving the memory state fixed. -/
theorem changes_off_cover {F : (I → Word t) →ₗ[Word t] (K → Word t)}
    {S : Finset I} (cover : Covers F S) (v : I → Word t) :
    ∃ u : I → Word t, F u = 0 ∧ ∀ i, i ∉ S → u i = v i := by
  obtain ⟨y, hy, eq⟩ := cover v
  refine ⟨v-y, by rw [map_sub, eq, sub_self], ?_⟩
  intro i hi
  simp [hy i hi]

variable [Fintype I] [DecidableEq I]

/-- Given the state, the full tuple outside S is still jointly uniform.
The test function can depend on both the state and this tuple. -/
theorem uniform_hidden {F : (I → Word t) →ₗ[Word t] (K → Word t)}
    {S : Finset I} (cover : Covers F S)
    (score : (K → Word t) → ({i // i ∉ S} → Word t) → ℕ) :
    Fintype.card ({i // i ∉ S} → Word t) * ∑ x, score (F x) (fun i => x i.val) =
      ∑ x, ∑ v, score (F x) v := by
  refine translation_sum F (fun x i => x i.val) ?_ score
  intro v
  let whole (i : I) := if hi : i ∉ S then v ⟨i, hi⟩ else 0
  obtain ⟨u, zero, hv⟩ := changes_off_cover cover whole
  refine ⟨u, fun x => ⟨by rw [map_add, zero, add_zero], ?_⟩⟩
  funext i
  simp [hv i.val i.property, whole, i.property]

/-- The probability of any single guess outside S is the reciprocal of
the alphabet size, even if the guess depends on every register. -/
theorem one_guess {F : (I → Word t) →ₗ[Word t] (K → Word t)}
    {S : Finset I} (cover : Covers F S) {i : I} (hi : i ∉ S)
    (guess : (K → Word t) → Word t) :
    Fintype.card (Word t) * (∑ x, if x i = guess (F x) then 1 else 0) =
      Fintype.card (I → Word t) := by
  have lift (v : Word t) :
      ∃ u, ∀ x, F (x+u) = F x ∧ (x+u) i = x i + v := by
    obtain ⟨u, zero, hv⟩ := changes_off_cover cover (fun _ => v)
    exact ⟨u, fun x => ⟨by rw [map_add, zero, add_zero], by simp [hv i hi]⟩⟩
  simpa using translation_sum F (fun x => x i) lift
    (fun z w => if w = guess z then 1 else 0)


/-- Number of correctly answered input-address pairs. -/
def hits (predict : (I → Word t) → I → Word t) : ℕ :=
  ∑ i, ∑ x, if x i = predict x i then 1 else 0

variable [Fintype K]

/-- For n positions, m <= n registers and Q high-word values the
uniform-address success rate is at most (m + (n-m)/Q)/n.
The count form is meaningful even for empty index types. -/
theorem linear_hits (F : (I → Word t) →ₗ[Word t] (K → Word t))
    (read : (K → Word t) → I → Word t) :
    Fintype.card (Word t) * hits (fun x => read (F x)) ≤
      Fintype.card (I → Word t) *
        (Fintype.card I + Fintype.card K * (Fintype.card (Word t) - 1)) := by
  obtain ⟨S, small, cover⟩ := small_cover F
  let Q := Fintype.card (Word t)
  let N := Fintype.card (I → Word t)
  have hQ : 0 < Q := Fintype.card_pos
  have bound (i : I) :
      Q * (∑ x, if x i = read (F x) i then 1 else 0) ≤
        N * (1 + if i ∈ S then Q - 1 else 0) := by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, Nat.add_sub_of_le hQ, mul_comm N]
      apply Nat.mul_le_mul_left
      calc
        _ ≤ ∑ _x : I → Word t, (1 : ℕ) := sum_le_sum fun x _ => by split <;> simp
        _ = N := by simp [N]
    · rw [ite_eq_right hi, add_zero, mul_one]
      exact (one_guess cover hi (fun z => read z i)).le
  unfold hits
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => bound i)).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_filter]
  have hS : univ.filter (fun i => i ∈ S) = S := by ext; simp
  rw [hS, sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _)

end TensorCuts.Retrieval

end
