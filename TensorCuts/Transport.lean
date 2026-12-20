module

public import TensorCuts.Product
public import Mathlib.Combinatorics.Hall.Basic

/-!
# Fractional peak and product certificates

A plan bounds the fractional peak from above. Nonnegative prices
normalized on the signal side bound it from below. Prices can be
indicators of a tight cut divided by its number of neighbors.
-/

@[expose] public section

namespace TensorCuts.Powers

open Finset

variable {I J : Type} [Fintype I] [Fintype J]

structure Plan (E : I → J → Prop) (w : I → ℝ) (c : ℝ) (F : I → J → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ F i j
  edge : ∀ i j, F i j ≠ 0 → E i j
  row : ∀ i, ∑ j, F i j = w i
  col : ∀ j, ∑ i, F i j ≤ c

structure Prices (E : I → J → Prop) (w : I → ℝ) (ρ : ℝ)
    (p : I → ℝ) (q : J → ℝ) : Prop where
  left : ∀ i, 0 ≤ p i
  right : ∀ j, 0 ≤ q j
  edge : ∀ i j, E i j → p i ≤ q j
  norm : ∑ j, q j = 1
  value : ∑ i, p i * w i = ρ

variable {E : I → J → Prop} {w p : I → ℝ} {c ρ : ℝ} {F : I → J → ℝ} {q : J → ℝ}

theorem Prices.lower (D : Prices E w ρ p q) (A : Plan E w c F) : ρ ≤ c := by
  calc
    ρ = ∑ i, ∑ j, p i * F i j := by simp_rw [← mul_sum, A.row, D.value]
    _ ≤ ∑ i, ∑ j, q j * F i j := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h : F i j = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_right (D.edge i j (A.edge i j h)) (A.nn i j)
    _ = ∑ j, q j * ∑ i, F i j := by rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ j, q j * c := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (A.col j) (D.right j)
    _ = c := by rw [← sum_mul, D.norm, one_mul]

variable {n : ℕ}

/-- Atomic powers. The product over an empty word is one. -/
def word (w : I → ℝ) (x : Fin n → I) := ∏ t, w (x t)

def allowed (E : I → J → Prop) (x : Fin n → I) (y : Fin n → J) := ∀ t, E (x t) (y t)

def kernel (F : I → J → ℝ) (x : Fin n → I) (y : Fin n → J) := ∏ t, F (x t) (y t)

theorem Plan.tensor (A : Plan E w c F) (m : ℕ) :
    Plan (allowed (n := m) E) (word w) (c^m) (kernel F) where
  nn x y := prod_nonneg fun t _ => A.nn (x t) (y t)
  edge x y h t := A.edge _ _ fun e => h (prod_eq_zero (mem_univ t) e)
  row x := by
    unfold kernel word
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => J) (fun t j => F (x t) j)]
    simp_rw [A.row]
  col y := by
    unfold kernel
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => I) (fun t i => F i (y t))]
    calc
      _ ≤ ∏ _t : Fin m, c := by
        exact prod_le_prod₀ (fun t _ => sum_nonneg fun i _ => A.nn i (y t))
          (fun t _ => A.col (y t))
      _ = _ := by simp

theorem Prices.tensor (D : Prices E w ρ p q) (m : ℕ) :
    Prices (allowed (n := m) E) (word w) (ρ^m) (word p) (word q) where
  left x := prod_nonneg fun t _ => D.left (x t)
  right y := prod_nonneg fun t _ => D.right (y t)
  edge x y e := by
    unfold word
    exact prod_le_prod₀ (fun t _ => D.left (x t)) (fun t _ => D.edge _ _ (e t))
  norm := by
    unfold word
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => J) (fun _ j => q j)]
    simp [D.norm]
  value := by
    unfold word
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => I) (fun _ i => p i * w i)]
    simp [D.value]

theorem fractional_exact (A : Plan E w ρ F) (D : Prices E w ρ p q) (m : ℕ) :
    Plan (allowed (n := m) E) (word w) (ρ^m) (kernel F) ∧
    ∀ {c G}, Plan (allowed (n := m) E) (word w) c G → ρ^m ≤ c :=
  ⟨A.tensor m, fun B => (D.tensor m).lower B⟩

/-- A single saturated neighborhood supplies a price certificate. -/
theorem cut_prices (S : Finset I) (T : Finset J) (hT : T.Nonempty)
    (he : ∀ i ∈ S, ∀ j, E i j → j ∈ T)
    (eq : ∑ i ∈ S, w i = ρ * (#T : ℝ)) :
    ∃ p q, Prices E w ρ p q := by
  classical
  have ht : 0 < (#T : ℝ) := by exact_mod_cast card_pos.mpr hT
  let a : ℝ := (#T : ℝ)⁻¹
  have ha : 0 ≤ a := (inv_pos.mpr ht).le
  refine ⟨fun i => if i ∈ S then a else 0, fun j => if j ∈ T then a else 0,
    fun i => by split <;> simp [ha], fun j => by split <;> simp [ha], ?_, ?_, ?_⟩
  · intro i j e
    by_cases hi : i ∈ S
    · simp [hi, he i hi j e]
    · simp only [hi, ↓reduceIte]
      split <;> simp [ha]
  · rw [← sum_filter]
    simp [a, ht.ne']
  · simp_rw [ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum, eq]
    unfold a
    rw [mul_left_comm, inv_mul_cancel₀ ht.ne', mul_one]

/-- The lower bound requires only one cut. The competing product plan can
correlate every coordinate of its output. -/
theorem cut_exact (A : Plan E w ρ F) (S : Finset I) (T : Finset J) (hT : T.Nonempty)
    (he : ∀ i ∈ S, ∀ j, E i j → j ∈ T)
    (eq : ∑ i ∈ S, w i = ρ * (#T : ℝ)) (m : ℕ) :
    Plan (allowed (n := m) E) (word w) (ρ^m) (kernel F) ∧
    ∀ {c G}, Plan (allowed (n := m) E) (word w) c G → ρ^m ≤ c := by
  obtain ⟨_, _, D⟩ := cut_prices S T hT he eq
  exact fractional_exact A D m

/-- Equal row masses and the matching column bound suffice for Hall. -/
theorem inject_of_plan {u : ℝ} (hu : 0 < u) (A : Plan E (fun _ => u) u F) :
    ∃ f, Function.Injective f ∧ ∀ i, E i (f i) := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective E).mp
  intro s
  let T := univ.filter fun j => ∃ i ∈ s, E i j
  have h : (#s : ℝ) * u ≤ (#T : ℝ) * u := by
    calc
      _ = ∑ i ∈ s, ∑ j, F i j := by simp [A.row]
      _ = ∑ j, ∑ i ∈ s, F i j := sum_comm
      _ ≤ ∑ j, if j ∈ T then u else 0 := by
        apply sum_le_sum
        intro j _
        split
        · exact (sum_le_univ_sum_of_nonneg fun i => A.nn i j).trans (A.col j)
        · rename_i h
          exact le_of_eq (sum_eq_zero fun i hi => by
            by_contra hn
            exact h (mem_filter.mpr ⟨mem_univ j, i, hi, A.edge i j hn⟩))
      _ = _ := by rw [← sum_filter]; simp
  have := (mul_le_mul_iff_left₀ hu).mp h
  exact_mod_cast this

end TensorCuts.Powers

end
