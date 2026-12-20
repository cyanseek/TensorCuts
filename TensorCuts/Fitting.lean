module

public import TensorCuts.Escape
public import TensorCuts.Minor

/-!
# When one can save the first rank

Each row uses at most one correction. On a prescribed entry the
correction is a full wrap. On other entries its denominator fits the grid.
The result annihilates a nonzero vector of powers of two.
-/

@[expose] public section

namespace TensorCuts.Masked

open Finset Matrix TensorCuts.Filtering

variable {V : Type} [Fintype V] [DecidableEq V] {b q : ℕ} {H : V → V → Prop}

theorem ratio_grid {a c : ℕ} (hg : c ≤ a+b) :
    OnGrid (2^b) ((2:ℝ)^a / 2^c) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hg
  refine ⟨(2:ℤ)^k, ?_⟩
  push_cast
  rw [← mul_div_assoc, ← pow_add, Nat.add_comm b a, hk, pow_add]
  field_simp

theorem escape_matrix (h : Escape b q H) :
    ∃ X : Matrix V V ℝ, Fits b q H X ∧ X.rank < Fintype.card V := by
  obtain ⟨u,⟨z,hz⟩,hu⟩ := h
  have he (i : V) : ∃ j, u j ≤ u i + b ∧ (H i j → u i = q ∧ u j = 0) := by
    rcases hu i with hi|⟨j,hn,hj⟩
    · exact ⟨z, by omega, fun _ => ⟨hi,hz⟩⟩
    · exact ⟨j, hj, fun hh => (hn hh).elim⟩
  choose f hf using he
  let y (i : V) := (2 : ℝ)^u i
  let A : Matrix V V ℝ := Matrix.of fun i j => if j = f i then y i / y j else 0
  have hy (i : V) : y i ≠ 0 := by unfold y; positivity
  have ha : A *ᵥ y = y := by
    ext i
    simp [mulVec, dotProduct, A, ite_mul, hy]
  refine ⟨1 - A, ?_, ?_⟩
  · intro i j
    rw [Matrix.sub_apply]
    constructor
    · have h0 : OnGrid (2^b) ((1 : Matrix V V ℝ) i j) := by
        refine ⟨(2:ℤ)^b * ((1 : Matrix V V ℤ) i j), ?_⟩
        simp [Matrix.one_apply]
      have h1 : OnGrid (2^b) (A i j) := by
        by_cases hj : j = f i
        · rw [hj]
          simpa [A, y] using ratio_grid (hf i).1
        · exact ⟨0, by simp [A,hj]⟩
      obtain ⟨r,hr⟩ := h0
      obtain ⟨s,hs⟩ := h1
      exact ⟨r-s, by rw [mul_sub, hr, hs, Int.cast_sub]⟩
    · intro hij
      by_cases hj : j = f i
      · subst j
        obtain ⟨h₁,h₂⟩ := (hf i).2 hij
        exact ⟨1, by simp [A, y, h₁, h₂]⟩
      · exact ⟨0, by simp [A,hj]⟩
  · apply lt_of_le_of_ne (rank_le_card_width _)
    intro hh
    have hk : (1 - A) *ᵥ y = 0 := by rw [sub_mulVec, one_mulVec, ha, sub_self]
    have hy0 := Matrix.eq_zero_of_mulVec_eq_zero (MatrixBound.full_det hh) hk
    exact hy z (congrFun hy0 z)

/-- The first rank can be saved precisely when bounded levels fail. -/
theorem fitting_iff (b q : ℕ) (H : V → V → Prop) :
    (∃ X : Matrix V V ℝ, Fits b q H X ∧ X.rank < Fintype.card V) ↔
      ¬ Levels b q H := by
  constructor
  · rintro ⟨X,hx,hs⟩ lev
    exact (ne_of_lt hs) (forced_rank hx lev)
  · exact fun hn => escape_matrix (escape_of_no_levels hn)

end TensorCuts.Masked

end
