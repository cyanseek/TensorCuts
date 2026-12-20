module

public import TensorCuts.Polynomial

/-!
# Direct storage attains the random-address bound

The same read function works for all low-digit vectors. It returns zero
for addresses with no register and reads the high word elsewhere.
-/
@[expose] public section

namespace TensorCuts.Retrieval

open Finset
variable {I K : Type} {t : ℕ}

/-- Store one chosen input per register. -/
def direct (slot : K → I) (k : K) : Expr I := .input (slot k)

/-- Divide a stored word by L to extract its high part. -/
noncomputable def copyRead (t : ℕ) (slot : K → I) (L : ℤ)
    (z : K → ℤ) (i : I) : Word t := by
  classical
  exact if h : ∃ k, slot k = i then ((z (Classical.choose h) / L : ℤ) : Word t) else 0

theorem copy_selected {a : I → ℤ} {L : ℤ} (pos : 0 < L)
    (lo : ∀ i, 0 ≤ a i) (hi : ∀ i, a i < L)
    (slot : K → I) (x : I → Word t) {i : I} (covered : ∃ k, slot k = i) :
    copyRead t slot L (cache (direct slot) a L x) i = x i := by
  classical
  have hx : (0 : ℤ) ≤ value a L x i :=
    add_nonneg (lo i) (mul_nonneg pos.le (Int.natCast_nonneg _))
  have hx' : value a L x i < L * (↑(2^(t+1) : ℕ) : ℤ) := by
    have bound : ((x i).val : ℤ) + 1 ≤ (↑(2^(t+1) : ℕ) : ℤ) := by
      exact_mod_cast (ZMod.val_lt (x i))
    unfold value
    linarith only [hi i, mul_le_mul_of_nonneg_left bound pos.le]
  simp only [copyRead, dite_eq_left covered, cache, direct, Expr.eval, Classical.choose_spec covered]
  rw [Int.emod_eq_of_lt hx hx']
  unfold value
  rw [Int.add_mul_ediv_left _ _ pos.ne', Int.ediv_eq_zero_of_lt (lo i) (hi i),
      zero_add, Int.cast_natCast, ZMod.natCast_zmod_val]

variable [Fintype I] [DecidableEq I] [Fintype K]

/-- For an injective assignment of registers to addresses the hits
count meets the polynomial upper bound for every valid low part. -/
theorem direct_hits (t : ℕ) {a : I → ℤ} {L : ℤ} (pos : 0 < L)
    (lo : ∀ i, 0 ≤ a i) (hi : ∀ i, a i < L)
    {slot : K → I} (inj : Function.Injective slot) :
    Fintype.card (Word t) *
      hits (fun x => copyRead t slot L (cache (direct slot) a L x)) =
      Fintype.card (I → Word t) *
        (Fintype.card I + Fintype.card K * (Fintype.card (Word t) - 1)) := by
  classical
  let S := univ.image slot
  let Q := Fintype.card (Word t)
  let N := Fintype.card (I → Word t)
  have hQ : 0 < Q := Fintype.card_pos
  have member (i : I) : i ∈ S ↔ ∃ k, slot k = i := by simp [S]
  have count (i : I) : Q * (∑ x, if x i =
        copyRead t slot L (cache (direct slot) a L x) i then 1 else 0) =
        N * (1 + if i ∈ S then Q-1 else 0) := by
    by_cases h : i ∈ S
    · have yes := (member i).mp h
      rw [ite_eq_left h, Nat.add_sub_of_le hQ, mul_comm N]
      simp [copy_selected pos lo hi slot _ yes, N]
    · have no := mt (member i).mpr h
      rw [ite_eq_right h, add_zero, mul_one]
      have cover : Covers (0 : (I → Word t) →ₗ[Word t] (K → Word t)) S :=
        fun _ => ⟨0, by simp [Supported], by simp⟩
      simpa [copyRead, no, Q, N] using one_guess cover h (fun _ => 0)
  unfold hits
  rw [mul_sum]
  refine (sum_congr rfl (fun i _ => count i)).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_filter]
  have hS : univ.filter (fun i => i ∈ S) = S := by ext; simp
  have size : S.card = Fintype.card K := (card_image_of_injective _ inj).trans card_univ
  rw [hS, sum_const, sum_const, size, card_univ, smul_eq_mul, smul_eq_mul, mul_one]

end TensorCuts.Retrieval

end
