module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# A divisibility obstruction to replicated packing

One column per vertex and k slots in each column. Every edge
supplies k identical jobs to be split between its endpoints.
The three edge classes are perfect matchings of four vertices.
-/

@[expose] public section

namespace TensorCuts.BalanceGraph

open Finset

abbrev Grid (k : ℕ) := Fin 4 → Fin k → ℕ

variable {k : ℕ}

def total (g : Grid k) (v : Fin 4) := ∑ j, g v j

structure Copies (H A B : Grid k) : Prop where
  h01 : total H 0 + total H 1 = k
  h23 : total H 2 + total H 3 = k
  a02 : total A 0 + total A 2 = k
  a13 : total A 1 + total A 3 = k
  b03 : total B 0 + total B 3 = k
  b12 : total B 1 + total B 2 = k

noncomputable def charge (a : ℝ) (h u v : ℕ) : ℝ :=
  h + a * u + (1-a) * v

private theorem fill {I : Type} [Fintype I] {f g : I → ℕ}
    (le : ∀ i, f i ≤ g i) (sum : ∑ i, g i ≤ ∑ i, f i) (i : I) : f i = g i := by
  by_contra ne
  exact (sum_lt_sum (fun j _ => le j)
    ⟨i, mem_univ _, (le i).lt_of_ne ne⟩).not_ge sum

/-- If every slot holds one heavy-or-b item and its number of a
items agrees with its number of b items, the replica count is even. -/
theorem even_of_full {H A B : Grid k} (c : Copies H A B)
    (full : ∀ i j, H i j + B i j = 1) (pair : ∀ i j, A i j = B i j) : Even k := by
  have eq (i : Fin 4) : total H i + total B i = k := by
    unfold total
    rw [← sum_add_distrib]
    simp [full]
  have same : A = B := funext fun i => funext (pair i)
  subst A
  have h := c.h01
  have a := c.a02
  have b := c.b12
  have e := eq 0
  have f := eq 1
  exact ⟨total B 0, by omega⟩

private theorem one_slot {a : ℝ} (ha : 0 < a) (half : a ≤ 1/2) {h u v : ℕ}
    (small : charge a h u v < 1 + min a (1-2*a)) :
    h+v ≤ 1 ∧ (h+v = 1 → u ≤ v) := by
  unfold charge at small
  have near : (h : ℝ) + a * u + (1-a) * v < 1+a :=
    small.trans_le (add_le_add le_rfl (min_le_left _ _))
  have twice : (h : ℝ) + a * u + (1-a) * v < 1+(1-2*a) :=
    small.trans_le (add_le_add le_rfl (min_le_right _ _))
  have au := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) u)
  have hv : (1-a) * (h+v : ℝ) ≤ (h : ℝ) + a * u + (1-a) * v := by
    nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) h)]
  constructor
  · by_contra! no
    have bound : (2 : ℝ) ≤ (h : ℝ) + v := by exact_mod_cast no
    nlinarith
  · intro eq
    by_contra! no
    have vu : (v : ℝ) + 1 ≤ u := by exact_mod_cast no
    have hv' : (h : ℝ) + v = 1 := by exact_mod_cast eq
    nlinarith


/-- Any number of odd copies has the same positive floor on the
excess, except at the endpoint where the two light weights coincide. -/
theorem odd_excess {H A B : Grid k} (c : Copies H A B) (odd : Odd k)
    {a : ℝ} (ha : 0 < a) (half : a ≤ 1/2) :
    ∃ i j, 1 + min a (1-2*a) ≤ charge a (H i j) (A i j) (B i j) := by
  by_contra! all
  have localBound := fun i j => one_slot ha half (all i j)
  have full : ∀ i j, H i j + B i j = 1 := by
    have le (x : Fin 4 × Fin k) : H x.1 x.2 + B x.1 x.2 ≤ 1 :=
      (localBound _ _).1
    have size : (∑ _ : Fin 4 × Fin k, 1) ≤
        ∑ x : Fin 4 × Fin k, (H x.1 x.2 + B x.1 x.2) := by
      simp only [Fintype.sum_prod_type, sum_add_distrib, Fin.sum_univ_four]
      simp only [sum_const, card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]
      have h := c.h01
      have h' := c.h23
      have b := c.b03
      have b' := c.b12
      unfold total at h h' b b'
      omega
    exact fun i j => fill le size (i,j)
  have pair : ∀ i j, A i j = B i j := by
    have le (x : Fin 4 × Fin k) : A x.1 x.2 ≤ B x.1 x.2 :=
      (localBound _ _).2 (full _ _)
    have size : (∑ x : Fin 4 × Fin k, B x.1 x.2) ≤ ∑ x : Fin 4 × Fin k, A x.1 x.2 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
      have u := c.a02
      have u' := c.a13
      have b := c.b03
      have b' := c.b12
      unfold total at u u' b b'
      omega
    exact fun i j => fill le size (i,j)
  exact (Nat.not_even_iff_odd.mpr odd) (even_of_full c full pair)


/-- A single copy always loses at least the smaller light weight,
even when the two light weights are equal. -/
theorem one_excess {H A B : Grid 1} (c : Copies H A B)
    {a : ℝ} (ha : 0 < a) (half : a ≤ 1/2) :
    ∃ i, 1 + a ≤ charge a (H i 0) (A i 0) (B i 0) := by
  by_contra! all
  have single (i : Fin 4) : H i 0 = 0 ∨ (A i 0 = 0 ∧ B i 0 = 0) := by
    by_contra! no
    have hh : (1 : ℝ) ≤ H i 0 := by
      exact_mod_cast show 1 ≤ H i 0 by omega
    have hsum : (1 : ℝ) ≤ (A i 0 : ℝ) + B i 0 := by
      exact_mod_cast show 1 ≤ A i 0 + B i 0 by omega
    have h := all i
    unfold charge at h
    nlinarith [Nat.cast_nonneg (α := ℝ) (B i 0)]
  obtain ⟨h, h', u, u', v, v'⟩ := c
  simp [total] at h h' u u' v v'
  have a0 := single 0
  have a1 := single 1
  have a2 := single 2
  have a3 := single 3
  omega


theorem two_fit (a : ℝ) : ∃ H A B : Grid 2, Copies H A B ∧
    ∀ i j, charge a (H i j) (A i j) (B i j) = 1 := by
  let H : Grid 2 := fun _ j => if j = 0 then 1 else 0
  let L : Grid 2 := fun _ j => if j = 0 then 0 else 1
  refine ⟨H, L, L, ?_, ?_⟩
  · constructor <;> simp [H, L, total, Fin.sum_univ_two]
  · intro i j
    by_cases h : j = 0 <;> simp [H, L, charge, h]

def threeH : Grid 3 := fun i j =>
  if j.val > i.val % 2 then 1 else 0

def threeA : Grid 3 := fun i j =>
  if j = 0 then (if i = 2 then 2 else 1) else
  if i = 3 ∧ j = 1 then 1 else 0

def threeB : Grid 3 := fun i j =>
  if j = 0 then (if i = 2 then 0 else 1) else
  if i = 1 ∧ j = 1 then 2 else
  if i = 3 ∧ j = 1 then 1 else 0

theorem three_copies : Copies threeH threeA threeB := by
  constructor <;> unfold total <;> decide +kernel

theorem three_fit {a : ℝ} (half : a ≤ 1/2) (i : Fin 4) (j : Fin 3) :
    charge a (threeH i j) (threeA i j) (threeB i j) ≤ 2*(1-a) := by
  have check : ∀ u v,
      (threeH u v, threeA u v, threeB u v) ∈
        [(1,0,0), (0,1,1), (0,2,0), (0,0,2)] := by
    decide +kernel
  let f (r : ℕ × ℕ × ℕ) := charge a r.1 r.2.1 r.2.2
  have good (r : ℕ × ℕ × ℕ)
      (hr : r ∈ [(1,0,0), (0,1,1), (0,2,0), (0,0,2)]) : f r ≤ 2*(1-a) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [f, charge] <;> linarith
  exact good _ (check i j)

end TensorCuts.BalanceGraph

end
