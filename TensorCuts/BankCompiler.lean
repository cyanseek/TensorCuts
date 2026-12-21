module

public import TensorCuts.ResidueBank

/-!
# Combining low-precision products without changing cuts

The output is an integer numerator on a single grid. The readout may
use a different representative. Its uniform error is measured from the
given readout, including when an entry is near a wrap boundary.
-/

@[expose] public section

namespace TensorCuts.BankBits

open Finset Matrix TensorCuts.MatrixBound

variable {I J S Z : Type} [Fintype I] [Fintype J] {M H n : ℕ}

def Ready (A : Matrix I J ℝ) (M H n : ℕ) : Prop :=
  (∃ B : ℝ, (∀ i j, |A i j| ≤ B) ∧ (H:ℝ)*B < (H:ℝ)^n) ∨
  (∃ D : ℕ, 0 < D ∧ (∀ i j, ∃ t : ℤ, (D:ℝ)*A i j = t) ∧
    (H:ℝ)*((D:ℝ)*(M:ℝ)^2) < (H:ℝ)^n)

theorem normalize {A : Matrix I J ℝ} (hm : 0 < M) (h : Ready A M H n) :
    Normal A M H n := by
  rcases h with (⟨_,ha,hb⟩|⟨_,hd,hg,hb⟩)
  · exact magnitude_normal A M ha hb
  · exact grid_normal A hm hd hg hb

omit [Fintype I] in
theorem integer_rank {T : Type} [Fintype T]
    (l : T → I → ℤ) (r : T → J → ℤ) :
    (realM (Matrix.of (fun i j => ∑ k, l k i * r k j))).rank ≤ Fintype.card T := by
  let L : Matrix I T ℝ := Matrix.of fun i k => l k i
  let R : Matrix T J ℝ := Matrix.of fun k j => r k j
  have he : realM (Matrix.of (fun i j => ∑ k, l k i * r k j)) = L*R := by
    ext i j
    simp [realM,L,R,Matrix.mul_apply]
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width L)

theorem compile_bank {A : Matrix I J ℝ} (hm : 0 < M) (hh : 0 < H)
    (h : Ready A M H n) :
    ∃ (X : Matrix I J ℤ) (z : I → J → ℤ), (realM X).rank ≤ A.rank * n ∧
      ∀ i j, |(H:ℝ)^2 * (A i j + (M:ℝ)*z i j) - (X i j:ℝ)| ≤
        (A.rank:ℝ)*((n:ℝ)+1)*H := by
  obtain ⟨s,a,b,z,hs,ha,hb,he⟩ := normalize hm h
  let l (u : Fin s × Fin n) (i : I) := digit H (a u.1 i) u.2.val
  let r (u : Fin s × Fin n) (j : J) := mate H (b u.1 j) u.2.val
  refine ⟨Matrix.of (fun i j => ∑ k, l k i * r k j), z, (integer_rank l r).trans ?_,?_⟩
  · simpa [Fintype.card_prod] using (Nat.mul_le_mul_right n hs)
  · intro i j
    rw [← he,Matrix.of_apply,Fintype.sum_prod_type,Int.cast_sum,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans
      (sum_le_sum (fun k _ => short_product hh (ha k i) (hb k j))) ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hs) (by positivity)) (by positivity)

variable [Fintype S]

def raw (A : S → Matrix I J ℝ) (L : S → Z → I) (R : S → Z → J) (z : Z) :=
  ∑ s, A s (L s z) (R s z)

def small (X : S → Matrix I J ℤ) (L : S → Z → I) (R : S → Z → J) (z : Z) :=
  ∑ s, X s (L s z) (R s z)

theorem compile_banks {A : S → Matrix I J ℝ} {N : S → ℕ}
    (hm : 0 < M) (hh : 0 < H) (h : ∀ s, Ready (A s) M H (N s))
    (L : S → Z → I) (R : S → Z → J) (U : Z → ℝ)
    (lift : ∀ z, ∃ w : ℤ, U z = raw A L R z + (M:ℝ)*w) :
    ∃ (X : S → Matrix I J ℤ) (V : Z → ℝ),
      (∀ s, (realM (X s)).rank ≤ (A s).rank * N s) ∧
      (∀ z, ∃ w : ℤ, V z = (small X L R z:ℝ)/(H:ℝ)^2 + (M:ℝ)*w) ∧
      ∀ z, |U z - V z| ≤ (∑ s, ((A s).rank:ℝ)*((N s:ℝ)+1))/(H:ℝ) := by
  choose X u hw he using fun s => compile_bank hm hh (h s)
  choose w hr using lift
  let diff (z : Z) := w z - ∑ s, u s (L s z) (R s z)
  let V (z : Z) := (small X L R z:ℝ)/(H:ℝ)^2 + (M:ℝ)*diff z
  refine ⟨X,V,hw,fun z => ⟨diff z,rfl⟩,?_⟩
  intro z
  have eq : (U z - V z)*(H:ℝ)^2 =
      ∑ s, ((H:ℝ)^2 * (A s (L s z) (R s z) + (M:ℝ)*u s (L s z) (R s z)) -
        (X s (L s z) (R s z):ℝ)) := by
    rw [hr]
    simp only [V,small,raw,diff,Int.cast_sub,Int.cast_sum,sum_sub_distrib,
      ← mul_sum,sum_add_distrib]
    field_simp
    ring
  have bound := (abs_sum_le_sum_abs (fun s =>
    (H:ℝ)^2 * (A s (L s z) (R s z) + (M:ℝ)*u s (L s z) (R s z)) -
      (X s (L s z) (R s z):ℝ)) univ).trans
    (sum_le_sum fun s _ => he s (L s z) (R s z))
  rw [← eq,abs_mul,show |(H:ℝ)^2|=(H:ℝ)^2 from abs_of_nonneg (sq_nonneg _),← sum_mul,pow_two,← mul_assoc] at bound
  have hp : (0:ℝ) < H := by positivity
  exact (le_div_iff₀ hp).mpr ((mul_le_mul_iff_left₀ hp).mp bound)

end TensorCuts.BankBits
