module

public import TensorCuts.PackingSide

/-!
# Several banks with unequal group sizes and one unsigned readout
-/

@[expose] public section

namespace TensorCuts.BankBits

open Finset TensorCuts.Fold

variable {S I J Z : Type} [Fintype S] {M H : ℕ} {r m n : S → ℕ}

noncomputable def regrouped (H : ℕ) (n : S → ℕ)
    (a : (s : S) → I → Fin (m s) → ℕ)
    (b : (s : S) → J → Fin (m s) → ℕ) (s : S) (i : I) (j : J) : ℝ :=
  ((∑ k, a s i k * b s j k : ℕ):ℝ)/(H:ℝ)^(n s)

theorem unsigned (hh : 1 < H) (hm : 0 < M) (hd : M ∣ H)
    (hw : ∀ s, r s ≤ m s * (n s + 1))
    (a : (s : S) → I → Fin (r s) → ℤ)
    (b : (s : S) → J → Fin (r s) → ℤ)
    (L : S → Z → I) (R : S → Z → J) (Y : Z → ℕ) (hy : ∀ z, Y z < M)
    (he : ∀ z, (∑ s, ∑ k, a s (L s z) k * b s (R s z) k) ≡
      (Y z:ℤ) [ZMOD (M:ℤ)])
    (hr : (∑ s, r s)*(M-1)^2 < H-1) :
    ∃ (u : (s : S) → I → Fin (m s) → ℕ)
      (v : (s : S) → J → Fin (m s) → ℕ),
      (∀ s i j, regrouped H n u v s i j ≤ (m s:ℝ)*H^(n s+2)) ∧
      ∀ z, ∃ (w : ℤ) (e : ℝ),
        (∑ s, regrouped H n u v s (L s z) (R s z)) =
          (Y z:ℝ)+e+(M:ℝ)*w ∧
        0 ≤ e ∧ e < 1 ∧ 0 ≤ (Y z:ℝ)+e ∧ (Y z:ℝ)+e < M ∧
        ((H:ℝ)-1)*e ≤ (∑ s, (r s:ℝ))*((M:ℝ)-1)^2 := by
  classical
  let P (s : S) := Classical.choice (groups_exist (hw s))
  let u (s : S) (i : I) (k : Fin (m s)) := lhs H M ((P s).terms k) (a s i)
  let v (s : S) (j : J) (k : Fin (m s)) := rhs H M (n s) ((P s).terms k) (b s j)
  refine ⟨u,v,fun s i j => (bank_lift hh hm hd (P s) (a s i) (b s j)).1,?_⟩
  intro z
  choose w e hp hb hs using fun s =>
    (bank_lift hh hm hd (P s) (a s (L s z)) (b s (R s z))).2
  obtain ⟨l,hl⟩ := Int.modEq_iff_dvd.mp (he z).symm
  have heq : (∑ s, ∑ k, a s (L s z) k * b s (R s z) k) = (Y z:ℤ)+(M:ℤ)*l :=
    by linarith
  have h1 : ((H:ℝ)-1)*(∑ s, e s) ≤ (∑ s, (r s:ℝ))*((M:ℝ)-1)^2 := by
    rw [mul_sum,sum_mul]
    exact sum_le_sum (fun s _ => hb s)
  have h2 : (∑ s, (r s:ℝ))*((M:ℝ)-1)^2 < (H:ℝ)-1 := by
    have h := Nat.cast_lt (α := ℝ) |>.mpr hr
    simpa [Nat.cast_sub (show 1 ≤ H by omega),Nat.cast_sub hm] using h
  have h3 : ∑ s, e s < 1 := by
    have ht : (0:ℝ) < (H:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hh)
    exact (mul_lt_mul_iff_right₀ ht).mp (by rw [mul_one];exact h1.trans_lt h2)
  have h4 : 0 ≤ ∑ s, e s := sum_nonneg fun s _ => hp s
  refine ⟨l+∑ s, w s,∑ s, e s,?_,h4,h3,by positivity,?_,h1⟩
  · have hu (s : S) : regrouped H n u v s (L s z) (R s z) =
        ((∑ k, a s (L s z) k * b s (R s z) k : ℤ):ℝ) + (M:ℝ)*w s + e s :=
      hs s
    simp only [hu,sum_add_distrib,← mul_sum,← Int.cast_sum,heq,Int.cast_add,Int.cast_mul,
      Int.cast_natCast]
    ring
  · have ht : (Y z:ℝ)+1 ≤ M := by exact_mod_cast hy z
    linarith

omit [Fintype S] in
theorem unique_readout {x y : ℝ} {u v : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x < M) (hy' : y < M)
    (h : x+(M:ℝ)*u = y+(M:ℝ)*v) : x = y := by
  have hp : (0:ℝ) ≤ M := Nat.cast_nonneg _
  rcases lt_trichotomy u v with hu|hu|hu
  · have he : (u:ℝ)+1 ≤ v := by exact_mod_cast hu
    linarith [mul_le_mul_of_nonneg_left he hp]
  · subst v; linarith
  · have he : (v:ℝ)+1 ≤ u := by exact_mod_cast hu
    linarith [mul_le_mul_of_nonneg_left he hp]

end TensorCuts.BankBits
