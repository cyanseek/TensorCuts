module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt

/-!
A rank factorization on a binary symplectic graph gives a two-cut
decomposition. The same factorization works on both cuts, even when the
matrix is not symmetric. The external Euclidean price theorem is separate.
-/

@[expose] public section
namespace TensorCuts.ParityBound

open Matrix Finset

variable {F I V J : Type} [Field F] [AddCommGroup V] [DecidableEq V] [Fintype V]

/-- A signed translation on a finite abelian group. -/
def shift (x : V) (c : V → F) : Matrix V V F :=
  Matrix.of fun i j => if i + x = j then c i else 0

theorem forward (x y i j : V) (c d : V → F) :
    (shift x c * (shift y d)ᵀ) i j =
      if i + x = j + y then c i * d j else 0 := by
  classical
  simp [Matrix.mul_apply, shift, ite_mul, eq_comm]

theorem backward (x y i j : V) (c d : V → F) :
    ((shift y d)ᵀ * shift x c) i j =
      if i + x = j + y then d (i-y) * c (i-y) else 0 := by
  classical
  simp [Matrix.mul_apply, shift, ite_mul, ← eq_sub_iff_add_eq]
  have he : j - x = i - y ↔ i = j + y - x := by
    rw [eq_comm, sub_eq_iff_eq_add, sub_add_eq_add_sub]
  by_cases e : j - x = i - y
  · rw [ite_eq_left e, ite_eq_left (he.mp e), e]
  · rw [ite_eq_right e, ite_eq_right (mt he.mpr e)]

theorem cancel (x y i j : V) (c d : V → F)
    (hc : ∀ u v, c (u+v) = c u * c v) (hd : ∀ u v, d (u+v) = d u * d v)
    (h : c y * d x = -1) :
    (shift x c * (shift y d)ᵀ) i j + ((shift y d)ᵀ * shift x c) i j = 0 := by
  rw [forward, backward]
  split
  · rename_i e
    have hi : c i = c (i-y) * c y := by rw [← hc, sub_add_cancel]
    have hj : d j = d (i-y) * d x := by
      rw [← hd, sub_add_eq_add_sub, e, add_sub_cancel_right]
    rw [hi, hj]
    calc
      _ = c (i-y) * d (i-y) * (c y * d x + 1) := by ring
      _ = 0 := by rw [h]; ring
  · exact add_zero _

theorem self (x i j : V) (c : V → F) (h : ∀ u, c u * c u = 1) :
    (shift x c * (shift x c)ᵀ) i j + ((shift x c)ᵀ * shift x c) i j =
      if i = j then 2 else 0 := by
  rw [forward, backward]
  by_cases e : i = j
  · subst j
    simp [h, one_add_one_eq_two]
  · simp [e]

variable [Fintype J]

/-- A channel factorization with inner index J × V. -/
def bank (U : I → J → F) (W : J → I → F) (P : I → Matrix V V F) :
    Matrix (I × V) (I × V) F :=
  (Matrix.of fun (a : I × V) (s : J × V) => (U a.1 s.1 / 2) * P a.1 a.2 s.2) *
  (Matrix.of fun (s : J × V) (b : I × V) => W s.1 b.1 * P b.1 b.2 s.2)

omit [AddCommGroup V] [DecidableEq V] in
theorem bank_entry (U : I → J → F) (W : J → I → F) (P : I → Matrix V V F)
    (a b : I) (i j : V) :
    bank U W P (a,i) (b,j) =
      (∑ l, U a l * W l b) / 2 * (P a * (P b)ᵀ) i j := by
  unfold bank
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.transpose_apply, div_eq_mul_inv]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro v _
  ring

omit [AddCommGroup V] [DecidableEq V] in
theorem bank_rank [Fintype I] (U : I → J → F) (W : J → I → F) (P : I → Matrix V V F) :
    (bank U W P).rank ≤ Fintype.card J * Fintype.card V := by
  rw [← Fintype.card_prod]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem crossing [Fintype I] [DecidableEq I] [NeZero (2:F)]
    (U : I → J → F) (W : J → I → F) (x : I → V) (c : I → V → F)
    (unit : ∀ a i, c a i * c a i = 1)
    (ch : ∀ a i j, c a (i+j) = c a i * c a j)
    (diag : ∀ a, ∑ l, U a l * W l a = 1)
    (support : ∀ a b, a ≠ b → (∑ l, U a l * W l b) ≠ 0 →
      c a (x b) * c b (x a) = -1) :
    ∃ A B : Matrix (I × V) (I × V) F,
      A.rank ≤ Fintype.card J * Fintype.card V ∧
      B.rank ≤ Fintype.card J * Fintype.card V ∧
      ∀ a b i j, A (a,i) (b,j) + B (a,j) (b,i) =
        if a = b ∧ i = j then 1 else 0 := by
  let P := fun a => shift (x a) (c a)
  refine ⟨bank U W P, bank U W (fun a => (P a)ᵀ), bank_rank .., bank_rank .., ?_⟩
  intro a b i j
  rw [bank_entry, bank_entry, transpose_transpose, ← mul_add]
  have he : ((P a)ᵀ * P b) j i = ((P b)ᵀ * P a) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  rw [he]
  by_cases e : a = b
  · subst b
    dsimp [P]
    rw [self _ _ _ _ (unit a), diag]
    by_cases f : i = j
    · simp [f, NeZero.ne (2:F)]
    · simp [f]
  · by_cases z : ∑ l, U a l * W l b = 0
    · simp [e, z]
    · dsimp [P]
      rw [cancel _ _ _ _ _ _ (ch a) (ch b) (support a b e z)]
      simp [e]

/-- Bits 1..2m come in pairs. The final parity bit is total a b m. -/
def total (a b : ℕ → ZMod 2) (m : ℕ) := ∑ i ∈ range m, (a i + b i)

def innerBits (a b u v : ℕ → ZMod 2) (m : ℕ) :=
  (∑ i ∈ range m, (a i * u i + b i * v i)) + total a b m * total u v m

theorem coordinates (a b u v : ℕ → ZMod 2) (m : ℕ) :
    (∑ i ∈ range m, ((b i + total a b i) * (u i + v i) +
      (v i + total u v i) * (a i + b i))) = innerBits a b u v m := by
  induction m with
  | zero => simp [total, innerBits]
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold innerBits total
    simp only [sum_range_succ]
    have h : (2 : ZMod 2) * (a m * u m) = 0 := by
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
    rw [← add_zero ((∑ i ∈ range m, (a i * u i + b i * v i)) +
      (∑ i ∈ range m, (a i + b i)) * (∑ i ∈ range m, (u i + v i))), ← h]
    ring

def sign (K : Type) [Field K] (z : ZMod 2) : K := if z = 0 then 1 else -1

theorem sign_add (a b : ZMod 2) : sign F (a+b) = sign F a * sign F b := by
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl <;>
    simp [sign, show (1 : ZMod 2) + 1 = 0 by decide]

def xcoord (m : ℕ) (a b : ℕ → ZMod 2) : Fin m → ZMod 2 :=
  fun i => a i + b i

def phase (K : Type) [Field K] (m : ℕ) (a b : ℕ → ZMod 2)
    (z : Fin m → ZMod 2) : K :=
  sign K (∑ i : Fin m, (b i + total a b i) * z i)

theorem pairing (m : ℕ) (a b u v : ℕ → ZMod 2) :
    phase F m a b (xcoord m u v) * phase F m u v (xcoord m a b) =
      sign F (innerBits a b u v m) := by
  unfold phase xcoord
  rw [← sign_add, ← Finset.sum_add_distrib, ← coordinates]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun i => (b i + total a b i) * (u i + v i) + (v i + total u v i) * (a i + b i)) m

theorem even_sets [Fintype I] [DecidableEq I] [NeZero (2:F)]
    (m : ℕ) (a b : I → ℕ → ZMod 2) (U : I → J → F) (W : J → I → F)
    (diag : ∀ s, ∑ l, U s l * W l s = 1)
    (fit : ∀ s t, s ≠ t → innerBits (a s) (b s) (a t) (b t) m = 0 →
      ∑ l, U s l * W l t = 0) :
    ∃ A B : Matrix (I × (Fin m → ZMod 2)) (I × (Fin m → ZMod 2)) F,
      A.rank ≤ Fintype.card J * 2^m ∧ B.rank ≤ Fintype.card J * 2^m ∧
      ∀ s t i j, A (s,i) (t,j) + B (s,j) (t,i) =
        if s = t ∧ i = j then 1 else 0 := by
  have card : Fintype.card (Fin m → ZMod 2) = 2^m := by
    simp [ZMod.card]
  rw [← card]
  apply crossing U W (fun s => xcoord m (a s) (b s))
    (fun s => phase F m (a s) (b s)) _ _ diag
  · intro s t h g
    rw [pairing]
    exact ite_eq_right (mt (fit s t h) g)
  · intro s i
    unfold phase sign
    split <;> simp
  · intro s i j
    simp only [phase, Pi.add_apply, mul_add, Finset.sum_add_distrib, sign_add]

/-- Numerical step, with price loss supplied separately by the caller. -/
theorem exponent (m s loss : ℝ) (hm : 0 ≤ m)
    (h : Real.sqrt (m^2 + (2*m)^2) - loss ≤ m + s) :
    (Real.sqrt 5 - 1)*m - loss ≤ s := by
  have hs : Real.sqrt (m^2 + (2*m)^2) = Real.sqrt 5 * m := by
    rw [show m^2 + (2*m)^2 = 5 * m^2 by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hm]
  rw [hs] at h
  linarith

end TensorCuts.ParityBound
