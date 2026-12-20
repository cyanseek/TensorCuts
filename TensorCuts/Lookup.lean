module

public import TensorCuts.Fitting

/-!
# Exact lookup on a rectangular mask by one crossed bank

A raw product has row index (i,l) and column index (k,j). The queried
cell is (i,j). Requiring correct scores for every candidate (k,l) is
therefore a matrix fitting problem. Restricting to the supported edges
loses no information about the minimum number of products.
-/

@[expose] public section

namespace TensorCuts.Masked

open Finset Matrix TensorCuts.Filtering

variable {I J : Type} [DecidableEq I] [DecidableEq J]
variable {b q v : ℕ} {E : Finset (I × J)}

def Visible (E : Finset (I × J)) (p z : I × J) : Prop := (p.1,z.2) ∈ E

def Mask (E : Finset (I × J)) (p z : E) : Prop := Visible E p.val z.val

noncomputable def bank (C D : I × J → Fin v → ℝ) : Matrix (I × J) (I × J) ℝ :=
  Matrix.of fun p z => ∑ t, C p t * D z t

def Lookup (b q : ℕ) (E : Finset (I × J)) (v : ℕ) : Prop :=
  ∃ C D : I × J → Fin v → ℝ, Fits b q (Visible E) (bank C D)

theorem restrict_bank (h : Lookup b q E v) :
    ∃ X : Matrix E E ℝ, Fits b q (Mask E) X ∧ X.rank ≤ v := by
  obtain ⟨C,D,h⟩ := h
  let A : Matrix E (Fin v) ℝ := Matrix.of fun p => C p.val
  let B : Matrix (Fin v) E ℝ := Matrix.of fun t z => D z.val t
  refine ⟨A * B, ?_, (rank_mul_le_left _ _).trans (by simpa using A.rank_le_card_width)⟩
  intro p z
  have hh := h p.val z.val
  simpa only [Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply, A, B, bank, Mask,
    Subtype.ext_iff] using hh

theorem extend_bank {X : Matrix E E ℝ} (h : Fits b q (Mask E) X) :
    Lookup b q E X.rank := by
  obtain ⟨A,B,he⟩ := features X
  let C (p : I × J) := if hp : p ∈ E then A ⟨p,hp⟩ else 0
  let D (z : I × J) := if hz : z ∈ E then B ⟨z,hz⟩ else 0
  refine ⟨C,D,?_⟩
  intro p z
  by_cases hp : p ∈ E ∧ z ∈ E
  · obtain ⟨hp,hz⟩ := hp
    have hh := h ⟨p,hp⟩ ⟨z,hz⟩
    rw [he] at hh
    simpa [bank, C, D, hp, hz, Matrix.one_apply, Mask, Subtype.ext_iff] using hh
  · have hb : bank C D p z = 0 := by
      by_cases hi : p ∈ E
      · have hj : z ∉ E := fun hj => hp ⟨hi,hj⟩
        simp [bank, D, hj]
      · simp [bank, C, hi]
    rw [hb]
    refine ⟨⟨0, by simp⟩, ?_⟩
    intro hh
    have hn : p ≠ z := by
      rintro rfl
      have hm : p ∈ E := hh
      exact hp ⟨hm,hm⟩
    exact ⟨0, by simp [hn]⟩

theorem save_iff (b q : ℕ) (E : Finset (I × J)) :
    (∃ v < E.card, Lookup b q E v) ↔ ¬ Levels b q (Mask E) := by
  rw [← fitting_iff]
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨X,hx,hr⟩ := restrict_bank h
    exact ⟨X,hx,by simpa using lt_of_le_of_lt hr hv⟩
  · rintro ⟨X,hx,hr⟩
    exact ⟨X.rank, by simpa using hr, extend_bank hx⟩

theorem direct_lookup (b q : ℕ) (E : Finset (I × J)) : Lookup b q E E.card := by
  have h : Fits b q (Mask E) 1 := by
    intro p z
    refine ⟨⟨(2:ℤ)^b * ((1 : Matrix E E ℤ) p z), ?_⟩, fun _ => ⟨0, by simp⟩⟩
    simp [Matrix.one_apply]
  simpa using extend_bank h

end TensorCuts.Masked

end
