module

public import TensorCuts.Cover
public import TensorCuts.Placement

/-!
# One additive checksum on every transversal split

A hash is a table for each field. The same checksum gate has a
factorization of width at most the range size on every sign pattern.
The count of collisions uses independent entries of the hash tables.
-/

@[expose] public section

namespace TensorCuts.Shortlist

open Finset TensorCuts.Multicut

variable {I A K : Type} [Fintype I] [AddCommGroup K]

def check (h : I → A → K) (x : I → A) := ∑ i, h i (x i)

def side (s : I → Bool) (h : I → A → K) (x : I → A) :=
  ∑ i, if s i then h i (x i) else -h i (x i)

theorem same_check (s : I → Bool) (h : I → A → K) (x y : I → A) :
    check h x = check h y ↔
    side s h (chooseSide s x y) = side s h (chooseSide s y x) := by
  have hh : check h x - check h y =
      side s h (chooseSide s x y) - side s h (chooseSide s y x) := by
    unfold check side
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases hs : s i <;> simp [chooseSide, hs, sub_eq_add_neg, add_comm]
  rw [← sub_eq_zero, hh, sub_eq_zero]

variable [Fintype K] [DecidableEq K]

theorem gate_factor (s : I → Bool) (h : I → A → K) (x y : I → A) :
    (if check h x = check h y then (1:ℝ) else 0) =
      ∑ j : K, (if side s h (chooseSide s x y) = j then (1:ℝ) else 0) *
        (if side s h (chooseSide s y x) = j then (1:ℝ) else 0) := by
  simp only [same_check s]
  simp [eq_comm]

variable [Fintype A] [DecidableEq I] [DecidableEq A]

theorem exact_collision (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K]
    {x y : I → A} (hne : x ≠ y) :
    Fintype.card K * (∑ h : I → A → K, if check h x = check h y then 1 else 0 : ℕ) =
      Fintype.card (I → A → K) := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := Function.ne_iff.mp hne
  let f (h : I → A → K) := check h x - check h y
  have lift (v : K) : ∃ u : I → A → K, ∀ h : I → A → K,
      () = () ∧ f (h+u) = f h + v := by
    let u (i : I) (a : A) := if i = j then (if a = x i then v else 0) else 0
    have hx : check u x = v := by simp [check, u]
    have hy : check u y = 0 := by simp [check, u, Ne.symm hj]
    have ha (h : I → A → K) (z : I → A) : check (h+u) z = check h z + check u z := by
      simp [check, sum_add_distrib]
    refine ⟨u,fun h => ⟨rfl,?_⟩⟩
    simp only [f,ha,hx,hy,add_zero]
    rw [add_sub_right_comm]
  have he := Retrieval.translation_sum (fun _ : I → A → K => ()) f lift
    (fun _ z => if z = 0 then 1 else 0)
  simpa [f, sub_eq_zero] using he

theorem few_collisions (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K]
    (S : Finset ((I → A) × (I → A))) (hs : ∀ e ∈ S, e.1 ≠ e.2) :
    ∃ h : I → A → K,
      Fintype.card K * #(S.filter fun e => check h e.1 = check h e.2) ≤ S.card := by
  have hb : (∑ h : I → A → K,
      Fintype.card K * #(S.filter fun e => check h e.1 = check h e.2)) ≤
      ∑ _ : I → A → K, S.card := by
    apply le_of_eq
    calc
      _ = ∑ e ∈ S, Fintype.card K * ∑ h : I → A → K,
          if check h e.1 = check h e.2 then 1 else 0 := by
        rw [← mul_sum, ← mul_sum, sum_comm (s := S)]
        simp [sum_boole]
      _ = ∑ _e ∈ S, Fintype.card (I → A → K) :=
        sum_congr rfl fun e he => exact_collision K (hs e he)
      _ = ∑ _h : I → A → K, S.card := by simp [mul_comm]
  obtain ⟨h,_,hh⟩ := exists_le_of_sum_le univ_nonempty hb
  exact ⟨h,hh⟩

end TensorCuts.Shortlist
