module

public import TensorCuts.Tune

/-!
# Signed translations of a score table

A binary checksum produces an exactly separable sign on every bank.
The finite orbit of translated, signed copies retains trace and energy.
Its average is the mean diagonal score times the identity.
-/

@[expose] public section

namespace TensorCuts.Weighted

open Finset TensorCuts.Shortlist TensorCuts.Multicut

variable {I A : Type} [Fintype I]

abbrev Bits (I A : Type) := I → A → ZMod 2
abbrev Choice (I A : Type) := (I → A) × Bits I A

def phase (h : Bits I A) (x y : I → A) : ℝ :=
  if check h x = check h y then 1 else -1

theorem phase_sq (h : Bits I A) (x y : I → A) : phase h x y ^ 2 = 1 := by
  unfold phase
  split <;> norm_num

def bitSign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

theorem bit_product (a b : ZMod 2) :
    (if a = b then (1:ℝ) else -1) = bitSign a * bitSign b := by
  have uniq : ∀ i j : ZMod 2, i ≠ 0 → j ≠ 0 → i = j := by decide
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0 <;> simp [bitSign,hb,eq_comm]
  by_cases hb : b = 0
  · simp [bitSign,hb,ha]
  · simp [bitSign,hb,uniq a b ha hb]

theorem phase_factor (s : I → Bool) (h : Bits I A) (x y : I → A) :
    phase h x y = bitSign (side s h (chooseSide s x y)) *
      bitSign (side s h (chooseSide s y x)) := by
  simp only [phase,same_check s,bit_product]

variable [DecidableEq I] [DecidableEq A] [Fintype A]

theorem phase_zero {x y : I → A} (hne : x ≠ y) : (∑ h : Bits I A, phase h x y) = 0 := by
  have he := exact_collision (ZMod 2) hne
  rw [ZMod.card] at he
  have hv : 2*(∑ h : Bits I A, if check h x = check h y then (1:ℝ) else 0) =
      Fintype.card (Bits I A) := by exact_mod_cast he
  have ht (h : Bits I A) : phase h x y =
      2*(if check h x = check h y then (1:ℝ) else 0)-1 := by
    unfold phase
    split <;> norm_num
  simp only [ht,sum_sub_distrib, ← mul_sum,hv,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_self]

variable [AddCommGroup A]

noncomputable def moved (U : Scores (I → A)) (z : Choice I A) : Scores (I → A) :=
  fun e => phase z.2 e.1 e.2 * U (e.1 + z.1, e.2 + z.1)

omit [DecidableEq I] [DecidableEq A] [Fintype A] in
theorem moved_diag (U : Scores (I → A)) (z : Choice I A) (x : I → A) :
    moved U z (x,x) = U (x+z.1,x+z.1) := by simp [moved,phase]

omit [DecidableEq A] in
theorem moved_trace (U : Scores (I → A)) (z : Choice I A) :
    trace (moved U z) = trace U := by
  simp only [trace,moved_diag]
  exact Equiv.sum_comp (Equiv.addRight z.1) (fun x => U (x,x))

omit [DecidableEq A] in
theorem moved_energy (U : Scores (I → A)) (z : Choice I A) :
    energy (moved U z) = energy U := by
  simp only [energy,moved,mul_pow,phase_sq,one_mul]
  exact Equiv.sum_comp (Equiv.addRight (z.1,z.1)) (fun e => U e ^ 2)

theorem moved_mean (U : Scores (I → A)) (a : ℝ)
    (ht : trace U = Fintype.card (I → A) * a) (e : (I → A) × (I → A)) :
    (∑ z : Choice I A, moved U z e) = Fintype.card (Choice I A) * (a * target e) := by
  rcases e with ⟨x,y⟩
  rw [Fintype.sum_prod_type]
  by_cases he : x = y
  · subst y
    have ho : ∑ t : I → A, U (x+t,x+t) = trace U :=
      Equiv.sum_comp (Equiv.addLeft x) (fun x => U (x,x))
    simp only [moved_diag,sum_const,card_univ,nsmul_eq_mul,← mul_sum,ho,ht,target,
      ite_true, Fintype.card_prod,Nat.cast_mul]
    ring
  · simp only [moved,← sum_mul,phase_zero he,zero_mul,sum_const_zero,target,he,
      ite_false,mul_zero]

end TensorCuts.Weighted
