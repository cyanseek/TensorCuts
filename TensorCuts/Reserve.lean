module

public import TensorCuts.Transport

/-!
# Reserving distinct prefixes and moving load

A positive weight per input letter pays for the multiplicity of
unread suffixes. The second estimate bounds mass re-sent from a
reserved suffix to a single output.
-/
@[expose] public section

namespace TensorCuts.Powers

open Finset

variable {I J D X : Type} [Fintype I] [Fintype J] [Fintype D] [Fintype X]
variable {E : I → J → Prop} {R : I → J → ℝ} {c u : ℝ} {m d k : ℕ}

/-- The index set X can include multiple copies of a single input prefix.
The suffix tag in D must distinguish the copies. -/
theorem reserve (w : I → ℝ) (v : D → ℝ) (x : X → (Fin m → I) × D)
    (hx : Function.Injective x) (hv : ∀ j, 0 ≤ v j)
    (hu : 0 < u) (big : ∀ a, u ≤ word w (x a).1 * v (x a).2)
    (nn : ∀ i j, 0 ≤ R i j) (edge : ∀ i j, R i j ≠ 0 → E i j)
    (row : ∀ i, ∑ j, R i j = 1)
    (A : Plan E w c (fun i j => w i * R i j))
    (bound : (∑ j, v j) * c^m ≤ u) :
    ∃ f, Function.Injective f ∧ ∀ a, allowed E (x a).1 (f a) := by
  classical
  have B := A.tensor m
  refine inject_of_plan (E := fun a y => allowed E (x a).1 y)
    (F := fun a y => u * kernel R (x a).1 y) hu ⟨?_, ?_, ?_, ?_⟩
  · exact fun a y => mul_nonneg hu.le (prod_nonneg fun t _ => nn _ _)
  · intro a y h t
    exact edge _ _ fun e => h (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ t) e))
  · intro a
    rw [← mul_sum]
    unfold kernel
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => J) (fun t j => R ((x a).1 t) j)]
    simp [row]
  · intro y
    let G := kernel (n := m) (fun i j => w i * R i j)
    calc
      _ ≤ ∑ t : (Fin m → I) × D, v t.2 * G t.1 y := by
        refine sum_le_sum_of_injOn x hx.injOn (subset_univ _) ?_
          (fun t _ _ => mul_nonneg (hv t.2) (B.nn t.1 y))
        intro a _
        change u * kernel R (x a).1 y ≤ v (x a).2 * G (x a).1 y
        unfold G kernel
        rw [prod_mul_distrib, ← mul_assoc, mul_comm (v (x a).2)]
        exact mul_le_mul_of_nonneg_right (big a) (prod_nonneg fun _ _ => nn _ _)
      _ = (∑ j, v j) * ∑ i, G i y := by
        rw [Fintype.sum_prod_type_right]
        simp_rw [← mul_sum, ← sum_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (B.col y)
        (sum_nonneg fun j _ => hv j)).trans bound

/-- One power of z for each light letter. No distributional assumption on
the set X is needed. -/
theorem reserve_light (L : I → ℕ) (x : X → (Fin m → I) × (Fin d → I))
    (hx : Function.Injective x) {z : ℝ} (hz : 0 < z) (z1 : z ≤ 1)
    (few : ∀ a, (∑ t, L ((x a).1 t)) + (∑ t, L ((x a).2 t)) ≤ k)
    (nn : ∀ i j, 0 ≤ R i j) (edge : ∀ i j, R i j ≠ 0 → E i j)
    (row : ∀ i, ∑ j, R i j = 1) (col : ∀ j, ∑ i, z^(L i) * R i j ≤ c)
    (bound : (∑ i, z^(L i))^d * c^m ≤ z^k) :
    ∃ f, Function.Injective f ∧ ∀ a, allowed E (x a).1 (f a) := by
  have A : Plan E (fun i => z^(L i)) c (fun i j => z^(L i) * R i j) := by
    refine ⟨fun i j => mul_nonneg (pow_nonneg hz.le _) (nn _ _),
      fun i j e => edge _ _ (right_ne_zero_of_mul e), ?_, col⟩
    intro i
    rw [← mul_sum, row, mul_one]
  refine reserve _ (word (n := d) (fun i => z^(L i))) x hx
    (fun a => prod_nonneg fun _ _ => pow_nonneg hz.le _) (pow_pos hz k) ?_ nn edge row A ?_
  · intro a
    unfold word
    rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← pow_add]
    exact pow_le_pow_of_le_one hz.le z1 (few a)
  · unfold word
    rw [← Fintype.prod_sum (κ := fun _ : Fin d => I) (fun _ i => z^(L i))]
    simpa using bound

/-- A new routing decision can use both the input and the old output. -/
def move (D : I → J → J → ℝ) (x : Fin d → I) (y z : Fin d → J) :=
  ∏ t, D (x t) (y t) (z t)

omit [Fintype I] in
theorem move_total {D : I → J → J → ℝ} (total : ∀ i j, ∑ l, D i j l = 1)
    (x : Fin d → I) (y : Fin d → J) : ∑ z, move D x y z = 1 := by
  unfold move
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => J) (fun t l => D (x t) (y t) l)]
  simp [total]

omit [Fintype J] in
/-- Resending all mass that came to y, independently per suffix letter,
puts exponentially little at any one z when y has enough good letters. -/
theorem spread {F : I → J → ℝ} {D : I → J → J → ℝ} (good : J → ℕ)
    {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (nn : ∀ i j, 0 ≤ F i j) (rn : ∀ i j l, 0 ≤ D i j l)
    (single : ∀ y z, ∑ i, F i y * D i y z ≤ r^(good y))
    (y z : Fin d → J) (many : k ≤ ∑ t, good (y t)) :
    ∑ x, kernel F x y * move D x y z ≤ r^k := by
  unfold kernel move
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => I) (fun t i => F i (y t) * D i (y t) (z t))]
  calc
    _ ≤ ∏ t, r^(good (y t)) := prod_le_prod₀
      (fun t _ => sum_nonneg fun i _ => mul_nonneg (nn _ _) (rn _ _ _))
      (fun t _ => single _ _)
    _ ≤ _ := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_of_le_one r0 r1 many

omit [Fintype J] in
/-- Any output receiving positive flow from a splittable row has
strictly subunit overlap with every alternative output. -/
theorem spread_strict {F : I → J → ℝ} (nn : ∀ i j, 0 ≤ F i j)
    (col : ∀ j, ∑ i, F i j ≤ 1) (cap : ∀ i j, R i j ≤ 1)
    {y : J} (good : ∃ i, 0 < F i y ∧ ∀ j, R i j < 1) (z : J) :
    ∑ i, F i y * R i z < 1 := by
  obtain ⟨a, ha, hl⟩ := good
  refine lt_of_lt_of_le (sum_lt_sum ?_ ?_) (col y)
  · intro i _
    simpa using mul_le_mul_of_nonneg_left (cap i z) (nn i y)
  · exact ⟨a, mem_univ _, by simpa using mul_lt_mul_of_pos_left (hl z) ha⟩

end TensorCuts.Powers

end
