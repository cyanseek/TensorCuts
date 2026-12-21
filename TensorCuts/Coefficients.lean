module

public import TensorCuts.WrapReward

/-!
# Four equally likely coefficient choices

The integer coefficients run through 1, 0, -1, 0. Moving one coordinate
by one gives a diagonal reward bound. Moving it by two cancels all
mixed terms involving that coordinate in the second moment.
-/

@[expose] public section

namespace TensorCuts.OneBit

open Finset

def coeff (u : ZMod 4) : ℤ := if u = 0 then 1 else if u = 2 then -1 else 0

theorem step_coeff : ∀ u : ZMod 4, coeff (u+1)-coeff u = 1 ∨
    coeff (u+1)-coeff u = -1 := by decide

theorem flip_coeff : ∀ u : ZMod 4, coeff (u+2) = -coeff u := by decide

theorem small_coeff : ∀ u : ZMod 4, coeff u ^ 2 ≤ 1 := by decide

abbrev Seeds (T : Type) := T → ZMod 4

variable {T : Type} [Fintype T] [DecidableEq T]

noncomputable def dot (s : Seeds T) (v : T → ℝ) := ∑ i, (coeff (s i):ℝ) * v i

def changeAt (i : T) (a : ZMod 4) : Seeds T := fun j => if j = i then a else 0

theorem dot_diff (s : Seeds T) (v : T → ℝ) (i : T) (a : ZMod 4) :
    dot (s + changeAt i a) v - dot s v = ((coeff (s i+a):ℝ) - coeff (s i))*v i := by
  unfold dot
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp [changeAt, sub_mul]
  · intro j _ hji
    simp [changeAt,hji]
  · simp

theorem step_size (s : Seeds T) (v : T → ℝ) (i : T) :
    |dot (s+changeAt i 1) v - dot s v| = |v i| := by
  rw [dot_diff,← Int.cast_sub]
  rcases step_coeff (s i) with h|h <;> simp [h]

theorem average_reward (v : T → ℝ) (i : T)
    (hl : 1/2 ≤ |v i|) (hu : |v i| ≤ 1) :
    (Fintype.card (Seeds T):ℝ) ≤ 4 * ∑ s, reward (dot s v) := by
  have he : (∑ s, reward (dot (s + changeAt i 1) v)) = ∑ s, reward (dot s v) :=
    Equiv.sum_comp (Equiv.addRight (changeAt i 1)) (fun s => reward (dot s v))
  have hb : (∑ _s : Seeds T, (1:ℝ)/2) ≤
      ∑ s, (reward (dot (s + changeAt i 1) v) + reward (dot s v)) := by
    exact sum_le_sum (fun s _ => paired_reward
      (by rwa [step_size]) (by rwa [step_size]))
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib,he] at hb
  linarith

theorem mixed_pair (s : Seeds T) (v : T → ℝ) (i : T) :
    (coeff (s i):ℝ)*v i * dot s v +
    (coeff ((s+changeAt i 2) i):ℝ)*v i * dot (s+changeAt i 2) v ≤ 2 * v i ^ 2 := by
  have he := dot_diff s v i 2
  rw [flip_coeff,Int.cast_neg] at he
  have h0 : (coeff (s i):ℝ)^2 ≤ 1 := by exact_mod_cast small_coeff (s i)
  simp only [Pi.add_apply,changeAt,ite_true,flip_coeff,Int.cast_neg]
  linarith only [mul_le_mul_of_nonneg_right h0 (sq_nonneg (v i)),
    congrArg (fun x : ℝ => (coeff (s i):ℝ)*v i*x) he]

theorem average_energy (v : T → ℝ) :
    ∑ s, (dot s v)^2 ≤ Fintype.card (Seeds T) * ∑ i, v i ^ 2 := by
  let term (i : T) (s : Seeds T) := (coeff (s i):ℝ)*v i * dot s v
  have hi (i : T) : ∑ s, term i s ≤ Fintype.card (Seeds T) * v i ^ 2 := by
    have he : ∑ s, term i (s+changeAt i 2) = ∑ s, term i s :=
      Equiv.sum_comp (Equiv.addRight (changeAt i 2)) (term i)
    have hp : ∑ s, (term i s + term i (s+changeAt i 2)) ≤
        ∑ _s : Seeds T, 2 * v i ^ 2 := sum_le_sum fun s _ => mixed_pair s v i
    rw [sum_add_distrib, he, sum_const, card_univ, nsmul_eq_mul] at hp
    linarith
  have hd (s : Seeds T) : (dot s v)^2 = ∑ i, term i s := by
    simp only [term,← sum_mul, dot, sq]
  simp only [hd]
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun i _ => hi i

end TensorCuts.OneBit
