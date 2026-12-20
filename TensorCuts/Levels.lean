module

public import TensorCuts.Screen

/-!
# Exact modular matrix fitting with unconstrained positions

The matrix is on a dyadic grid everywhere and reads as the identity
at prescribed positions. A bounded integer labeling of the unspecified
positions forces full real rank, even if the factors are arbitrary reals.
-/

@[expose] public section

namespace TensorCuts.Masked

open Finset Matrix TensorCuts.Filtering

variable {V : Type} [Fintype V] [DecidableEq V]
variable {b q : ℕ} {H : V → V → Prop}

def Fits (b q : ℕ) (H : V → V → Prop) (X : Matrix V V ℝ) : Prop :=
  ∀ i j, OnGrid (2^b) (X i j) ∧ (H i j → Read (2^q) (X i j) ((1 : Matrix V V ℝ) i j))

def Levels (b q : ℕ) (H : V → V → Prop) : Prop :=
  ∃ f : V → ℕ, (∀ i, b * f i < q) ∧ ∀ i j, ¬ H i j → f j < f i

/-- A unit lower triangular matrix in a possibly non-injective grading. -/
theorem unit (f : V → ℕ) (Z : Matrix V V ℤ) (hd : ∀ i, Z i i = 1)
    (hl : ∀ i j, Z i j ≠ 0 → i = j ∨ f j < f i) : Z.det = 1 := by
  rw [Matrix.det_apply', sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [hd]
  intro σ _ hn
  have hex : ∃ i, Z (σ i) i = 0 := by
    by_contra! h
    have hc (i : V) (_ : i ∈ univ) : f i ≤ f (σ i) := by
      rcases hl _ _ (h i) with he|he
      · rw [he]
      · exact he.le
    have hh := (sum_eq_sum_iff_of_le hc).mp (Equiv.sum_comp σ f).symm
    apply hn
    ext i
    exact ((hl _ _ (h i)).resolve_right (not_lt_of_ge (hh i (mem_univ _)).ge))
  obtain ⟨i, hi⟩ := hex
  rw [prod_eq_zero (f := fun j => Z (σ j) j) (mem_univ i) hi, mul_zero]

theorem grid_scale {x : ℝ} (h : OnGrid (2^b) x) {a c : ℕ} (hgap : c+b ≤ a) :
    ∃ z : ℤ, (2 : ℝ)^a * x / 2^c = z := by
  obtain ⟨k,hk⟩ := h
  push_cast at hk
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hgap
  refine ⟨(2:ℤ)^s * k, ?_⟩
  rw [hs, pow_add, pow_add]
  push_cast
  rw [← hk]
  field_simp

theorem read_scale {x u : ℝ} (h : Read (2^q) x u) {a c : ℕ}
    (hc : c < q) (hu : u = 0 ∨ a = c) :
    ∃ z : ℤ, (2 : ℝ)^a * x / 2^c = u + 2*z := by
  obtain ⟨k,hk⟩ := h
  push_cast at hk
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hc
  refine ⟨-((2:ℤ)^(a+s) * k), ?_⟩
  rw [show x = u - 2^q * k by linarith, hs, pow_add, pow_succ]
  push_cast
  rcases hu with h0|h0
  · rw [h0, pow_add]
    field_simp
    ring
  · rw [h0, pow_add]
    field_simp
    ring


/-- After a diagonal change of coordinates, the observed entries are the
identity modulo two. All other entries are integral and strictly lower. -/
theorem scale_decomposition {X : Matrix V V ℝ} (h : Fits b q H X) (lev : Levels b q H) :
    ∃ (L R : Matrix V V ℝ) (Z N : Matrix V V ℤ),
      Z.det = 1 ∧ L * X * R = (Int.castRingHom ℝ).mapMatrix (Z + (2 : ℤ) • N) := by
  classical
  obtain ⟨f,hf,hf'⟩ := lev
  let g (i : V) := b * f i
  let F (i j : V) := (2 : ℝ)^(g i) * X i j / 2^(g j)
  have hex (i j : V) : ∃ u v : ℤ,
      F i j = u + 2*v ∧ (i = j → u = 1) ∧ (u ≠ 0 → i = j ∨ f j < f i) := by
    by_cases hh : H i j
    · have hx : (1 : Matrix V V ℝ) i j = 0 ∨ g i = g j := by
        by_cases he : i = j
        · exact Or.inr (congrArg g he)
        · exact Or.inl (by simp [he])
      obtain ⟨v,hv⟩ := read_scale ((h i j).2 hh) (hf j) hx
      refine ⟨if i = j then 1 else 0, v, ?_, by simp +contextual, ?_⟩
      · simpa [F, Matrix.one_apply] using hv
      · by_cases he : i = j <;> simp [he]
    · have hj := hf' i j hh
      have hg : g j + b ≤ g i := by
        simpa [g, Nat.mul_succ] using Nat.mul_le_mul_left b hj
      obtain ⟨u,hu⟩ := grid_scale (h i j).1 hg
      refine ⟨u, 0, by simpa [F] using hu, ?_, fun _ => Or.inr hj⟩
      rintro rfl
      exact (lt_irrefl _ hj).elim
  choose u v hh using hex
  let Z := Matrix.of u
  let N := Matrix.of v
  refine ⟨diagonal fun i => (2:ℝ)^(g i), diagonal fun j => ((2:ℝ)^(g j))⁻¹,
    Z, N, unit f Z (fun i => (hh i i).2.1 rfl) (fun i j => (hh i j).2.2), ?_⟩
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simpa [F, Z, N, div_eq_mul_inv, Matrix.smul_apply] using (hh i j).1

theorem forced_rank {X : Matrix V V ℝ} (h : Fits b q H X) (lev : Levels b q H) :
    X.rank = Fintype.card V := by
  obtain ⟨L,R,Z,N,hz,he⟩ := scale_decomposition h lev
  have hn : (L * X * R).det ≠ 0 := by
    rw [he, ← RingHom.map_det]
    change ((Z + (2 : ℤ) • N).det : ℝ) ≠ 0
    exact_mod_cast odd_det Z N hz
  apply le_antisymm X.rank_le_card_width
  rw [← rank_of_det_ne_zero hn]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end TensorCuts.Masked

end
