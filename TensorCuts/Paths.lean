module

public import TensorCuts.Capacity

/-!
# Simultaneous savings on disjoint directed paths

Use one kernel vector per path. Their restrictions to the last vertices
form an identity matrix, so their contributions to the nullity add.
-/

@[expose] public section

namespace TensorCuts.Masked

open Finset Matrix TensorCuts.Filtering

variable {V G : Type} [Fintype V] [Fintype G] [DecidableEq V] [DecidableEq G]
variable {b q s : ℕ} {H : V → V → Prop}

omit [DecidableEq G] in
theorem vector_fit (Y : Matrix V G ℝ)
    (hy : ∀ i, ∃ j r, OnGrid (2^b) r ∧ (H i j → Read (2^q) r 0) ∧
      ∀ g, Y i g = r * Y j g) :
    ∃ X : Matrix V V ℝ, Fits b q H X ∧ X.rank + Y.rank ≤ Fintype.card V := by
  choose f r hf using hy
  let A : Matrix V V ℝ := Matrix.of fun i j => if j = f i then r i else 0
  have ha : A * Y = Y := by
    ext i g
    simpa [Matrix.mul_apply, A, ite_mul] using ((hf i).2.2 g).symm
  refine ⟨1 - A, ?_, rank_add_rank_le_card_of_mul_eq_zero
    (by rw [Matrix.sub_mul, Matrix.one_mul, ha, sub_self])⟩
  intro i j
  rw [Matrix.sub_apply]
  constructor
  · have h0 : OnGrid (2^b) ((1 : Matrix V V ℝ) i j) := by
      refine ⟨(2:ℤ)^b * ((1 : Matrix V V ℤ) i j), ?_⟩
      simp [Matrix.one_apply]
    have h1 : OnGrid (2^b) (A i j) := by
      by_cases hj : j = f i
      · simpa [A,hj] using (hf i).1
      · exact ⟨0, by simp [A,hj]⟩
    obtain ⟨x,hx⟩ := h0
    obtain ⟨z,hz⟩ := h1
    exact ⟨x-z, by rw [mul_sub, hx, hz, Int.cast_sub]⟩
  · intro hij
    by_cases hj : j = f i
    · subst j
      obtain ⟨z,hz⟩ := (hf i).2.1 hij
      push_cast at hz
      exact ⟨-z, by simp [A]; linarith⟩
    · exact ⟨0, by simp [A,hj]⟩

theorem whole_turn {n : ℕ} (h : q ≤ n) : Read (2^q) ((2:ℝ)^n) 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨-((2:ℤ)^k), by simp [pow_add]⟩


theorem paths (p : G × Fin (s+1) → V) (hin : Function.Injective p)
    (hole : ∀ g (t : Fin s), ¬ H (p (g,t.succ)) (p (g,t.castSucc)))
    (hb : q ≤ b*s) :
    ∃ X : Matrix V V ℝ, Fits b q H X ∧ X.rank + Fintype.card G ≤ Fintype.card V := by
  classical
  let base (e : G × Fin (s+1)) (g : G) : ℝ :=
    if e.1 = g then 2^(b*(s-e.2.val)) else 0
  let Y : Matrix V G ℝ := Matrix.of (Function.extend p base 0)
  have he (e) (g) : Y (p e) g = base e g := congrFun (hin.extend_apply base 0 e) g
  have hs : Fintype.card G ≤ Y.rank := by
    let last (g : G) := p (g, Fin.last s)
    have hsub : Y.submatrix last id = 1 := by
      ext g k
      simp [last,he,base,Matrix.one_apply]
    have hu := rank_submatrix_le Y last id
    rwa [hsub, rank_one] at hu
  have hy (i) : ∃ j r, OnGrid (2^b) r ∧ (H i j → Read (2^q) r 0) ∧
      ∀ g, Y i g = r * Y j g := by
    by_cases h : ∃ e, p e = i
    · obtain ⟨⟨g,t⟩,rfl⟩ := h
      induction t using Fin.cases with
      | zero =>
        refine ⟨p (g, Fin.last s), (2:ℝ)^(b*s),
          ⟨(2:ℤ)^b * 2^(b*s),by push_cast; rfl⟩, fun _ => whole_turn hb, ?_⟩
        intro k
        by_cases hk : g = k <;> simp [he,base,hk]
      | succ t =>
        refine ⟨p (g,t.castSucc), (1:ℝ)/2^b, ⟨1,by push_cast; field_simp⟩,
          fun h => (hole g t h).elim, ?_⟩
        intro k
        by_cases hk : g = k
        · simp only [he,base,hk,ite_true,Fin.val_succ,Fin.val_castSucc]
          have ht : s - t.val = s - (t.val+1) + 1 := by omega
          rw [ht, Nat.mul_add, Nat.mul_one, pow_add]
          field_simp
        · simp [he,base,hk]
    · refine ⟨i,0,⟨0, by simp⟩,fun _ => ⟨0,by simp⟩,?_⟩
      intro g
      simp [Y, Function.extend_apply' (f := p) base (0 : V → G → ℝ) i h]
  obtain ⟨X,hx,hr⟩ := vector_fit Y hy
  exact ⟨X,hx,by omega⟩

variable {I J : Type} [DecidableEq I] [DecidableEq J] {E : Finset (I × J)}

theorem pack (p : G × Fin (s+1) → E) (hin : Function.Injective p)
    (hole : ∀ g (t : Fin s), ¬ Mask E (p (g,t.succ)) (p (g,t.castSucc)))
    (hb : q ≤ b*s) :
    ∃ v, Lookup b q E v ∧ v + Fintype.card G ≤ E.card := by
  obtain ⟨X,hx,hr⟩ := paths p hin hole hb
  exact ⟨X.rank, extend_bank hx, by simpa using hr⟩

end TensorCuts.Masked

end
