module

public import TensorCuts.BankLattice

/-!
# Bounded factors for a bank with bounded entries

On a spanning family of rows, take a maximal absolute minor. The left
factors are columns of the bank and Cramer's rule bounds the right ones.
-/

@[expose] public section

namespace TensorCuts.BankBits

open Matrix Finset TensorCuts.MatrixBound

variable {I J : Type} [Fintype I] [Fintype J] {s : ℕ}

theorem volume_columns (A : Matrix (Fin s) J ℝ) (h : A.rank = s) :
    ∃ (c : Fin s → J) (b : Fin s → J → ℝ),
      (∀ k j, |b k j| ≤ 1) ∧ ∀ i j, A i j = ∑ k, A i (c k) * b k j := by
  classical
  obtain ⟨c₀,_,hc,_⟩ := columns A h
  have hd : (A.submatrix id c₀).det ≠ 0 := full_det
    (hc.trans (Fintype.card_fin s).symm)
  let g (c : Fin s → J) := |(A.submatrix id c).det|
  obtain ⟨c,_,hmax⟩ := exists_max_image univ g ⟨c₀,mem_univ _⟩
  let M := A.submatrix id c
  have hpos : 0 < |M.det| := lt_of_lt_of_le (abs_pos.mpr hd) (hmax c₀ (mem_univ _))
  have hm : M.det ≠ 0 := abs_pos.mp hpos
  let u (j : J) := M.det⁻¹ • M.cramer (A.col j)
  refine ⟨c,fun i j => u j i,?_,?_⟩
  · intro k j
    have eq : M.updateCol k (A.col j) = A.submatrix id (Function.update c k j) := by
      ext a b
      by_cases hb : b = k
      · subst b; simp
      · simp [hb,M,Function.update]
    change |M.det⁻¹ * M.cramer (A.col j) k| ≤ 1
    rw [cramer_apply,eq,abs_mul,abs_inv,inv_mul_le_iff₀ hpos,mul_one]
    exact hmax _ (mem_univ _)
  · intro i j
    have he : M *ᵥ u j = A.col j := by
      unfold u
      rw [mulVec_smul,mulVec_cramer,inv_smul_smul₀ hm]
    exact (congrFun he i).symm

theorem bounded_factors (A : Matrix I J ℝ) {B : ℝ} (h : ∀ i j, |A i j| ≤ B) :
    ∃ (a : Fin A.rank → I → ℝ) (b : Fin A.rank → J → ℝ),
      (∀ k i, |a k i| ≤ B) ∧ (∀ k j, |b k j| ≤ 1) ∧
      ∀ i j, A i j = ∑ k, a k i * b k j := by
  obtain ⟨f,hf,hr⟩ := spanning_rows A
  obtain ⟨c,b,hb,he⟩ := volume_columns (A.submatrix f id) hf
  refine ⟨fun k i => A i (c k), b,fun k i => h _ _,hb,?_⟩
  intro i j
  obtain ⟨u,hu⟩ := hr i
  calc
    _ = ∑ k, A (f k) j * u k := hu j
    _ = ∑ k, (∑ t, A (f k) (c t) * b t j) * u k :=
      sum_congr rfl fun k _ => congrArg (· * u k) (he k j)
    _ = ∑ t, A i (c t) * b t j := by
      simp only [sum_mul, hu]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

end TensorCuts.BankBits
