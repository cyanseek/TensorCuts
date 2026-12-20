module

public import TensorCuts.Transport

/-!
# Arithmetic certificates for repeated packing

Columns record a choice of one bin and a multiset of labels in it.
Every bin and label is requested the same number of times. A signed
identity, a positive witness, prices, and a congruence determine the
eventual set of feasible repetition counts.
-/

@[expose] public section

namespace TensorCuts.Repetition

open Finset

variable {J I : Type} [Fintype J] [Fintype I]

def inner (u v : I → ℤ) : ℤ := ∑ i, u i * v i

def Realizes (A : J → I → ℤ) (x : J → ℤ) (k : ℕ) : Prop :=
  ∀ i, ∑ j, x j * A j i = (k : ℤ)

def Feasible (A : J → I → ℤ) (k : ℕ) : Prop :=
  ∃ x : J → ℤ, (∀ j, 0 ≤ x j) ∧ Realizes A x k

variable {A : J → I → ℤ} {k K g m : ℕ} {x : J → ℤ}

theorem Realizes.eval (h : Realizes A x k) (y : I → ℤ) :
    ∑ j, x j * inner y (A j) = (k : ℤ) * ∑ i, y i := by
  unfold inner
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← h i, sum_mul]
  exact sum_congr rfl (fun j _ => by ring)

/-- A separating price rules out every positive repetition. -/
theorem separator {y : I → ℤ} (total : ∑ i, y i < 0)
    (cost : ∀ j, 0 ≤ inner y (A j)) (hk : 0 < k) : ¬ Feasible A k := by
  rintro ⟨w, hw, ok⟩
  have h := sum_nonneg (s := univ) (fun j _ => mul_nonneg (hw j) (cost j))
  rw [ok.eval] at h
  exact (mul_neg_of_pos_of_neg (by exact_mod_cast hk : 0 < (k : ℤ)) total).not_ge h

/-- The four numerical fields of a feasible certificate. -/
structure Certificate (A : J → I → ℤ) (K g m : ℕ) where
  counts : J → ℤ
  signed : J → ℤ
  price : I → ℤ
  residues : I → ℤ
  positive : 0 < K
  period : 0 < g
  modulus : 0 < m
  plan : Realizes A counts K
  sign : Realizes A signed g
  nn : ∀ j, 0 ≤ counts j
  total : ∑ i, price i = 0
  dual : ∀ j, 0 ≤ inner price (A j)
  active : ∀ j, inner price (A j) = 0 ↔ 0 < counts j
  support : ∀ j, counts j = 0 → signed j = 0
  cong : ∀ j, 0 < counts j → (m : ℤ) ∣ inner residues (A j)
  order : g = m / Nat.gcd m (∑ i, residues i).natAbs

variable (C : Certificate A K g m)

/-- Positive counts in any feasible assignment occur only on the
certified maximal support. -/
theorem Certificate.supported (h : Realizes A x k) (nn : ∀ j, 0 ≤ x j)
    {j : J} (pos : 0 < x j) : 0 < C.counts j := by
  have z := h.eval C.price
  rw [C.total, mul_zero] at z
  have e := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun j _ => mul_nonneg (nn j) (C.dual j))).mp z j (mem_univ j)
  exact (C.active j).mp ((mul_eq_zero.mp e).resolve_left pos.ne')

theorem of_divisible_product {a b t : ℕ} (ha : 0 < a) (h : a ∣ b*t) :
    a / Nat.gcd a t ∣ b := by
  have hd := Nat.gcd_pos_of_pos_left t ha
  apply (Nat.coprime_div_gcd_div_gcd hd).dvd_of_dvd_mul_right
  apply (Nat.mul_dvd_mul_iff_right hd).mp
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

include C in
theorem Certificate.divides (ok : Feasible A k) : g ∣ k := by
  obtain ⟨w, nn, h⟩ := ok
  have d : (m : ℤ) ∣ (k : ℤ) * ∑ i, C.residues i := by
    rw [← h.eval]
    apply dvd_sum
    intro j _
    by_cases e : w j = 0
    · simp [e]
    · exact dvd_mul_of_dvd_right (C.cong j (C.supported h nn (lt_of_le_of_ne (nn j) (Ne.symm e)))) _
  have absd := Int.natAbs_dvd_natAbs.mpr d
  rw [Int.natAbs_mul] at absd
  rw [C.order]
  exact of_divisible_product C.modulus absd

def Certificate.size := ∑ j, (C.signed j).natAbs

/-- A signed combination can be repaired by adding a large balanced
batch. Every supported column is then available at least t times. -/
theorem Certificate.padding (u v t : ℕ) (hv : v ≤ K) (hu : K*C.size+t ≤ u) :
    ∃ w, Realizes A w (u*K+v*g) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ j, 0 < C.counts j → (t : ℤ) ≤ w j := by
  let w : J → ℤ := fun j => (u : ℤ)*C.counts j+(v : ℤ)*C.signed j
  have pos (j) (hj : 0 < C.counts j) : (t : ℤ) ≤ w j := by
    have small : (C.signed j).natAbs ≤ C.size :=
      single_le_sum (f := fun i => (C.signed i).natAbs) (fun i _ => Nat.zero_le _) (mem_univ j)
    have lo : v * (C.signed j).natAbs + t ≤ u :=
      (Nat.add_le_add_right (Nat.mul_le_mul hv small) t).trans hu
    have bound : (v : ℤ) * ((C.signed j).natAbs : ℤ) + t ≤ u := by exact_mod_cast lo
    have low : -C.signed j ≤ ((C.signed j).natAbs : ℤ) := by omega
    have big := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ C.counts j by omega)
      (Int.natCast_nonneg u)
    have loss := mul_le_mul_of_nonneg_left low (Int.natCast_nonneg v)
    unfold w
    linarith
  refine ⟨w, ?_, ?_, pos⟩
  · intro i
    unfold w
    simp_rw [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, C.plan i, C.sign i]
    simp
  · intro j
    by_cases h : C.counts j = 0
    · simp [w, h, C.support j h]
    · exact (Int.natCast_nonneg _).trans (pos j (lt_of_le_of_ne (C.nn j) (Ne.symm h)))

/-- Above an explicit threshold all multiples of the period are
feasible, with t copies of every active column still available. -/
theorem Certificate.abundant {t : ℕ} (big : (K*C.size+t)*K*g ≤ k) (d : g ∣ k) :
    ∃ w, Realizes A w k ∧ (∀ j, 0 ≤ w j) ∧
      ∀ j, 0 < C.counts j → (t : ℤ) ≤ w j := by
  have hu := (Nat.le_div_iff_mul_le C.positive).mpr
    ((Nat.le_div_iff_mul_le C.period).mpr big)
  have hq : K*C.size+t ≤ k/g/K*g := hu.trans (Nat.le_mul_of_pos_right _ C.period)
  have hv := (Nat.mod_lt (k/g) C.positive).le
  have p := C.padding _ _ _ hv hq
  have eq : k/g/K*g*K+k/g%K*g = k := by
    calc
      _ = (k/g%K+K*(k/g/K))*g := by ring
      _ = _ := by rw [Nat.mod_add_div, Nat.div_mul_cancel d]
  rwa [eq] at p

theorem Certificate.eventual (big : (K*C.size)*K*g ≤ k) :
    Feasible A k ↔ g ∣ k := by
  refine ⟨C.divides, fun d => ?_⟩
  obtain ⟨w, hw, nn, _⟩ := C.abundant (t := 0) big d
  exact ⟨w, nn, hw⟩

end TensorCuts.Repetition

end
