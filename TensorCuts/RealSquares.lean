module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-! A real [1024,1024,32768] identity, indexed by the field of 32 elements. -/
@[expose] public section
noncomputable section
namespace TensorCuts.RealSquares

open Finset
variable {K : Type} [Field K] [CharP K 2]

theorem two : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2

theorem dup (x : K) : x+x = 0 := by rw [← two_mul, two, zero_mul]

theorem square (x y : K) : (x+y)^2 = x^2+y^2 := by
  rw [add_sq, two]
  ring

def tr (z : K) := z + z^2 + z^4 + z^8 + z^16

theorem tr_add (x y : K) : tr (x+y) = tr x + tr y := by
  have a : (x+y)^4 = x^4 + y^4 := by rw [show 4=2*2 by decide, pow_mul, square, square]; ring
  have b : (x+y)^8 = x^8 + y^8 := by rw [show 8=4*2 by decide, pow_mul, a, square]; ring
  have c : (x+y)^16 = x^16 + y^16 := by rw [show 16=8*2 by decide, pow_mul, b, square]; ring
  unfold tr
  rw [a, b, c, square]
  ring

theorem tr_one : tr (1:K) = 1 := by
  simp only [tr, one_pow]
  rw [dup, zero_add, dup, zero_add]

variable [Fintype K] (size : Fintype.card K = 32)
include size

omit [CharP K 2] in
theorem frob (x : K) : x^32 = x := by
  simpa only [size] using FiniteField.pow_card x

omit [CharP K 2] in
theorem tr_sq (z : K) : tr (z^2) = tr z := by
  calc
    _ = z^2+z^4+z^8+z^16+z^32 := by unfold tr; ring
    _ = _ := by rw [frob size]; unfold tr; ring

theorem tr_bit (z : K) : tr z = 0 ∨ tr z = 1 := by
  have e : tr z ^ 2 = tr z := by
    calc
      _ = tr (z^2) := by unfold tr; simp only [square]; ring
      _ = _ := tr_sq size _
  exact mul_eq_zero.mp (show tr z * (tr z - 1) = 0 by rw [mul_sub, mul_one, ← sq, e, sub_self]) |>.imp_right sub_eq_zero.mp

open scoped Classical

def chi (z : K) : ℝ := if tr z = 0 then 1 else -1

theorem chi_add (x y : K) : chi (x+y) = chi x * chi y := by
  unfold chi
  rw [tr_add]
  rcases tr_bit size x with h|h <;> rcases tr_bit size y with g|g <;>
    simp [h,g,dup]

theorem flip (u w : K) (hu : u ≠ 0) :
    tr (u * (w + u^3)^10) = tr (u*w^10)+1 := by
  have h31 : u^31=1 := by
    apply mul_right_cancel₀ hu
    rw [one_mul, ← pow_succ]
    exact frob size u
  have h8 : (w+u^3)^8=w^8+u^24 := by
    rw [show 8=2*2*2 by decide, pow_mul, pow_mul, square, square, square]
    ring
  have h : (u^7*w^8)^8 = u^25*w^2 := by
    calc
      _ = (u^31*u^25) * (w^32)^2 := by ring
      _ = _ := by rw [h31,one_mul,frob size]
  have g : tr (u^25*w^2) = tr (u^7*w^8) := by
    rw [← h, show 8=2*2*2 by decide, pow_mul, pow_mul, tr_sq size, tr_sq size, tr_sq size]
  have e : u*(w+u^3)^10 = u*w^10 + (u^7*w^8+u^25*w^2) + u^31 := by
    rw [show 10=8+2 by decide, pow_add, h8, square]
    ring
  rw [e,h31,tr_add,tr_add,tr_add,g,dup,add_zero,tr_one]

theorem chi_flip (u w : K) (hu : u ≠ 0) :
    chi (u*(w+u^3)^10) = -chi (u*w^10) := by
  unfold chi
  rw [flip size u w hu]
  rcases tr_bit size (u*w^10) with h|h <;> simp [h,dup]

omit size
omit [Fintype K] in
theorem shift_r (a r s : K) : a+(r+s)+r = a+s := by
  rw [add_assoc,add_comm (r+s),← add_assoc r,dup,zero_add]

omit [Fintype K] in
theorem cubic (a b c r s : K) :
    b + ((a+r)^3+(a+s)^3) + (c+(r^3+s^3)) + (a+(r+s))^3 =
      b+c+a^3+(r+s)^3 := by
  have third (x : K) : x^3 = x^2*x := by ring
  simp only [third, square]
  calc
    _ = b+c+a^2*a+(r^2+s^2)*(r+s) +
          2*(a^3+a^2*r+a^2*s+a*r^2+a*s^2+r^3+s^3) := by ring
    _ = _ := by rw [two]; ring

def term (X Y : K → K → ℝ) (r a b c : K) : ℝ :=
  chi (r*(b+c+a^3)^10) * X r (b+(a+r)^3) * Y (a+r) (c+r^3)

omit [Fintype K] in
theorem sw (b x y : K) : b+(x+y)+y=b+x := by
  rw [add_assoc, add_assoc, dup, add_zero]

variable (X Y : K → K → ℝ)

include size in
theorem pair_cancel (r s a b c : K) (h : r ≠ s) :
    term X Y r (a+(r+s)) (b+((a+r)^3+(a+s)^3)) (c+(r^3+s^3)) *
    term X Y s (a+(r+s)) (b+((a+r)^3+(a+s)^3)) (c+(r^3+s^3)) =
    -(term X Y r a b c * term X Y s a b c) := by
  have hu : r+s ≠ 0 := by
    intro e
    apply h
    calc
      r = r+s+s := by rw [add_assoc,dup,add_zero]
      _ = s := by rw [e, zero_add]
  have hs : a+(r+s)+s = a+r := by rw [add_comm r s,shift_r]
  have he : ∀ x y z : K, x+(y+z)+y=x+z := by
    intro x y z
    rw [add_comm y z, sw]
  have hc := chi_flip size (r+s) (b+c+a^3) hu
  simp only [add_mul, chi_add size] at hc
  unfold term
  rw [cubic,shift_r,hs,sw,sw,he,he]
  linear_combination
    X r (b+(a+r)^3) * X s (b+(a+s)^3) * Y (a+r) (c+r^3) * Y (a+s) (c+s^3) * hc

include size in
theorem offdiag (r s : K) (h : r ≠ s) :
    (∑ a, ∑ b, ∑ c, term X Y r a b c * term X Y s a b c) = 0 := by
  let f := fun a b c => term X Y r a b c * term X Y s a b c
  have e : (∑ a, ∑ b, ∑ c, f a b c) = -(∑ a, ∑ b, ∑ c, f a b c) := by
    simp only [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.addRight (r+s)) _ _ ?_
    intro a
    refine Fintype.sum_equiv (Equiv.addRight ((a+r)^3+(a+s)^3)) _ _ ?_
    intro b
    refine Fintype.sum_equiv (Equiv.addRight (r^3+s^3)) _ _ ?_
    intro c
    have t := (congrArg Neg.neg (pair_cancel size X Y r s a b c h)).symm
    rw [neg_neg] at t
    exact t
  change (∑ a, ∑ b, ∑ c, f a b c) = 0
  linarith

omit [CharP K 2] in
theorem diagonal (r : K) :
    (∑ a, ∑ b, ∑ c, term X Y r a b c * term X Y r a b c) =
    (∑ b, X r b ^ 2) * (∑ a, ∑ c, Y a c ^ 2) := by
  have t (a b c : K) : term X Y r a b c * term X Y r a b c =
      X r (b+(a+r)^3)^2 * Y (a+r) (c+r^3)^2 := by
    unfold term chi
    split <;> ring
  simp only [t]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ ?_
  intro a
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight ((a+r)^3)) _ _ ?_
  intro b
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addRight (r^3)) _ _ (fun _ => rfl)

include size in
theorem identity :
    (∑ a, ∑ b, ∑ c, (∑ r, term X Y r a b c)^2) =
      (∑ r, ∑ b, X r b^2) * (∑ a, ∑ c, Y a c^2) := by
  have local_sum (r : K) :
      (∑ s, ∑ a, ∑ b, ∑ c, term X Y r a b c * term X Y s a b c) =
      (∑ b, X r b^2) * (∑ a, ∑ c, Y a c^2) := by
    rw [Finset.sum_eq_single r, diagonal X Y r]
    · exact fun s _ hs => offdiag size X Y r s (Ne.symm hs)
    · simp
  have change_order (g : K → K → K → K → ℝ) :
      (∑ a, ∑ b, ∑ c, ∑ r, g a b c r) = ∑ r, ∑ a, ∑ b, ∑ c, g a b c r := by
    rw [Finset.sum_comm (f := fun r a => ∑ b, ∑ c, g a b c r)]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm (f := fun r b => ∑ c, g a b c r)]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  conv_lhs => simp only [sq, Finset.sum_mul_sum]
  rw [change_order]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [change_order]
  exact local_sum r

abbrev GF32 := GaloisField 2 5

local instance fieldSize : Fintype GF32 := Fintype.ofFinite _

theorem count : Fintype.card GF32 = 32 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 5 (by decide)

theorem real_identity (P Q : GF32 → GF32 → ℝ) :
    (∑ a, ∑ b, ∑ c, (∑ r, term P Q r a b c)^2) =
      (∑ r, ∑ b, P r b^2) * (∑ a, ∑ c, Q a c^2) := by
  exact identity count P Q

end TensorCuts.RealSquares
