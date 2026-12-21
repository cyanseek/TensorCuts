module

public import TensorCuts.Window

/-!
# A low-height representative of each grid-valued bank

The denominator may be odd. It only has to be shared by entries of the
same bank. Each of the integral factors is reduced independently.
-/

@[expose] public section

namespace TensorCuts.BankBits

open Finset Matrix

variable {I J : Type} [Fintype I] [Fintype J] {D M H n : ℕ}

def Normal (A : Matrix I J ℝ) (M H n : ℕ) : Prop :=
  ∃ (s : ℕ) (a : Fin s → I → ℝ) (b : Fin s → J → ℝ) (z : I → J → ℤ),
    s ≤ A.rank ∧ (∀ k i, (H:ℝ)*|a k i| < (H:ℝ)^n) ∧
    (∀ k j, |b k j| ≤ 1) ∧
    ∀ i j, ∑ k, a k i * b k j = A i j + (M:ℝ)*z i j

theorem magnitude_normal (A : Matrix I J ℝ) (M : ℕ) {B : ℝ}
    (ha : ∀ i j, |A i j| ≤ B) (hb : (H:ℝ)*B < (H:ℝ)^n) :
    Normal A M H n := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := bounded_factors A ha
  exact ⟨A.rank,a,b,fun _ _ => 0,le_rfl,fun k i =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h₁ k i) (by positivity)) hb,h₂,
    fun i j => by simpa using (h₃ i j).symm⟩

def remInt (M D : ℕ) (t : ℤ) := t % ((M:ℤ)*D)

theorem rem_range (hm : 0 < M) (hd : 0 < D) (t : ℤ) :
    0 ≤ (remInt M D t:ℝ) ∧ (remInt M D t:ℝ) < (M:ℝ)*D := by
  have hp : 0 < (M:ℤ)*D := by positivity
  exact ⟨by exact_mod_cast Int.emod_nonneg t hp.ne',
    by exact_mod_cast Int.emod_lt_of_pos t hp⟩

theorem rem_dot {s : ℕ} (l r : Fin s → ℤ) (M D : ℕ) :
    ∃ z : ℤ, ∑ k, remInt M D (l k) * remInt M D (r k) =
      (∑ k, l k * r k) + ((M:ℤ)*D)*z := by
  have h : (M:ℤ)*D ∣ (∑ k, remInt M D (l k)*remInt M D (r k)) -
      (∑ k, l k*r k) := by
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro k _
    exact Int.modEq_iff_dvd.mp ((Int.mod_modEq (l k) _).mul
      (Int.mod_modEq (r k) _)).symm
  obtain ⟨z,hz⟩ := h
  exact ⟨z,by linarith⟩

theorem grid_normal (A : Matrix I J ℝ) (hm : 0 < M) (hd : 0 < D)
    (hg : ∀ i j, ∃ t : ℤ, (D:ℝ)*A i j = t)
    (hb : (H:ℝ)*((D:ℝ)*(M:ℝ)^2) < (H:ℝ)^n) : Normal A M H n := by
  obtain ⟨s,l,r,hs,hg⟩ := rational_factors A D hd hg
  choose z hz using fun i j => rem_dot (fun k => l k i) (fun k => r k j) M D
  let a (k : Fin s) (i : I) := (remInt M D (l k i):ℝ)*M
  let b (k : Fin s) (j : J) := (remInt M D (r k j):ℝ)/((M:ℝ)*D)
  refine ⟨s,a,b,z,hs,?_,?_,?_⟩
  · intro k i
    have ⟨hp,ht⟩ := rem_range hm hd (l k i)
    have he : |a k i| ≤ (D:ℝ)*M^2 := by
      unfold a
      rw [abs_of_nonneg (mul_nonneg hp (by positivity))]
      exact (mul_le_mul_of_nonneg_right ht.le (by positivity : 0 ≤ (M:ℝ))).trans
        (le_of_eq (by ring))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity)) hb
  · intro k j
    have ⟨hp,ht⟩ := rem_range hm hd (r k j)
    unfold b
    rw [abs_of_nonneg (div_nonneg hp (by positivity)),div_le_iff₀ (by positivity),one_mul]
    exact ht.le
  · intro i j
    have hp : (0:ℝ) < D := by positivity
    apply (mul_left_cancel₀ hp.ne')
    rw [mul_add,hg,mul_sum]
    have hh := congrArg (fun t : ℤ => (t:ℝ)) (hz i j)
    simp only [Int.cast_add,Int.cast_mul,Int.cast_sum,Int.cast_natCast] at hh
    calc
      _ = ∑ k, (remInt M D (l k i):ℝ)*remInt M D (r k j) := by
        apply sum_congr rfl
        intro k _
        unfold a b
        field_simp
      _ = _ := by rw [hh,Int.cast_sum]; simp only [Int.cast_mul]; ring

end TensorCuts.BankBits
