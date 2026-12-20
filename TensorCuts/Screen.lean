module

public import TensorCuts.Parity

/-!
# Screening queries by an integer lift of a binary mask

Only the crossed width is multiplied by the real rank of the lift.
The original two real factorizations need not be integral. The grid is
required on the final sum, exactly where the congruence is used.
-/

@[expose] public section

namespace TensorCuts.Filtering

open Finset Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]

theorem features (W : Matrix I I ℝ) :
    ∃ a b : I → Fin W.rank → ℝ, ∀ i j, W i j = ∑ t, a i t * b j t := by
  let P := W.mulVecLin.range
  let e := Module.finBasis ℝ P
  let y (j : I) : P := ⟨W.col j, Pi.single j 1, W.mulVec_single_one j⟩
  refine ⟨fun i t => (e t).val i, fun j t => e.repr (y j) t, ?_⟩
  intro i j
  have h := congrArg (fun z : P => z.val) (e.sum_repr (y j))
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  have he := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y, col_apply] at he
  exact he.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

abbrev Factors (I J : Type) := I → I → J → ℝ

abbrev Table (I : Type) := I → I → I → I → ℝ

noncomputable def score (A B : Factors I J) (C D : Factors I K) : Table I :=
  fun i j k l => (∑ u, A i j u * B k l u) + ∑ t, C i l t * D j k t

theorem factor_mask (W : Matrix I I ℝ) (A B : Factors I J) (C D : Factors I K) :
    ∃ (A' : Factors I J) (C' D' : Factors I (K × Fin W.rank)),
      ∀ i j k l, score A' B C' D' i j k l = W i j * score A B C D i j k l := by
  obtain ⟨a,b,h⟩ := features W
  refine ⟨fun i j u => W i j * A i j u, fun i l t => C i l t.1 * a i t.2,
    fun j k t => D j k t.1 * b j t.2, ?_⟩
  intro i j k l
  rw [score, score, mul_add, mul_sum, mul_sum, Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h, sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

def OnGrid (S : ℤ) (x : ℝ) : Prop := ∃ z : ℤ, S*x = z

def Read (M : ℤ) (x u : ℝ) : Prop := ∃ z : ℤ, u-x = (M : ℝ)*z

theorem screen_entry {W E S M : ℤ} {x u : ℝ} (gx : OnGrid S x) (rd : Read M x u)
    (he : W ≡ E [ZMOD S*M]) :
    OnGrid S (W*x) ∧ Read M (W*x) (E*u) := by
  obtain ⟨z, hz⟩ := gx
  obtain ⟨g, hg⟩ := rd
  obtain ⟨t, ht⟩ := he.dvd
  have ht' : (E : ℝ) - W = S * (M : ℝ) * t := by exact_mod_cast ht
  constructor
  · refine ⟨W*z, ?_⟩
    rw [mul_left_comm, hz, Int.cast_mul]
  · refine ⟨E*g+t*z, ?_⟩
    push_cast
    linear_combination (E : ℝ) * hg + x * ht' + (M : ℝ)*t*hz

/-- Apply an arbitrary integer lift of the query selector. -/
theorem screen {S M : ℤ} (W E : Matrix I I ℤ)
    (hw : ∀ i j, W i j ≡ E i j [ZMOD S*M])
    (A B : Factors I J) (C D : Factors I K) (U : Table I)
    (hg : ∀ i j k l, OnGrid S (score A B C D i j k l))
    (hu : ∀ i j k l, Read M (score A B C D i j k l) (U i j k l)) :
    ∃ (A' : Factors I J) (C' D' : Factors I (K × Fin ((Int.castRingHom ℝ).mapMatrix W).rank)),
      ∀ i j k l, OnGrid S (score A' B C' D' i j k l) ∧
        Read M (score A' B C' D' i j k l) (E i j * U i j k l) := by
  obtain ⟨A', C', D', h⟩ := factor_mask ((Int.castRingHom ℝ).mapMatrix W) A B C D
  refine ⟨A',C',D', ?_⟩
  intro i j k l
  rw [h]
  exact screen_entry (hg i j k l) (hu i j k l) (hw i j)

noncomputable def wanted (i j k l : I) : ℝ := if i = k ∧ j = l then 1 else 0

noncomputable def row (U : Table I) (i j : I) :=
  ∑ k, ∑ l, (U i j k l - wanted i j k l)^2

noncomputable def masked (E : Matrix I I ℤ) (U : Table I) : Table I :=
  fun i j k l => E i j * U i j k l

theorem row_screen (U : Table I) (E : Matrix I I ℤ) (i j : I)
    (h : E i j = 0 ∨ E i j = 1) :
    1 - row (masked E U) i j = E i j * (1 - row U i j) := by
  rcases h with h0|h1
  · have hz : row (masked E U) i j = 1 := by
      unfold row masked
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · simp [wanted, h0]
      · intro k _ hk
        simp [wanted, h0, hk.symm]
    simp [hz,h0]
  · simp [row, masked, h1]

theorem gain_screen (U : Table I) (E : Matrix I I ℤ)
    (h : ∀ i j, E i j = 0 ∨ E i j = 1) :
    (∑ i, ∑ j, (1 - row (masked E U) i j)) =
      ∑ i, ∑ j, E i j * (1 - row U i j) :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => row_screen U E i j (h i j)

/-- The parity law can be screened at the exact lift-rank cost. -/
theorem screen_parity {S M : ℤ} {h : ℕ} (hb : S * M = (2 : ℤ)^h)
    (A B : Factors (Finset I) J) (C D : Factors (Finset I) K) (U : Table (Finset I))
    (hg : ∀ i j k l, OnGrid S (score A B C D i j k l))
    (hu : ∀ i j k l, Read M (score A B C D i j k l) (U i j k l)) :
    ∃ (A' : Factors (Finset I) J) (C' D' : Factors (Finset I)
        (K × Fin (∑ j ∈ Icc 1 h, (Fintype.card I).choose j))),
      ∀ i j k l, OnGrid S (score A' B C' D' i j k l) ∧
        Read M (score A' B C' D' i j k l) (oddBit (i ∩ j) * U i j k l) := by
  rw [← real_optimal I h]
  exact screen (trunc I h) (Matrix.of fun i j => oddBit (i ∩ j))
    (by intro i j; rw [hb]; exact trunc_lift _ _) A B C D U hg hu

end TensorCuts.Filtering

end
