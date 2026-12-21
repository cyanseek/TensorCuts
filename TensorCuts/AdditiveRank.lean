module

public import TensorCuts.HalfTest

/-!
# Cost of changing scalars in one cut

A real channel with a rational side survives any additive projection.
A bound on the rational dimension of the entries gives another test.
-/

@[expose] public section

namespace TensorCuts.Change

open Matrix Finset TensorCuts.BankBits

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def Stable (A : Matrix I J ℝ) (r : ℕ) := ∀ f : ScalarMap, (A.map f).rank ≤ r

theorem rat_mul (f : ScalarMap) (c : ℚ) (x : ℝ) :
    f ((c:ℝ)*x) = c*f x := by
  simpa only [Rat.smul_def] using map_rat_smul f c x

omit [Fintype K] [Fintype I] [Fintype J] in
theorem channel (f : ScalarMap) (a : I → ℝ) (b : J → ℝ)
    (h : (∀ i, ∃ c : ℚ, a i = c) ∨ (∀ j, ∃ c : ℚ, b j = c)) :
    ∃ (l : I → ℝ) (r : J → ℝ), ∀ i j, f (a i*b j) = l i*r j := by
  rcases h with h|h
  · refine ⟨a,fun j => f (b j),fun i j => ?_⟩
    obtain ⟨c,hc⟩ := h i
    rw [hc,rat_mul]
  · refine ⟨fun i => f (a i),b,fun i j => ?_⟩
    obtain ⟨c,hc⟩ := h j
    rw [hc,mul_comm,rat_mul,mul_comm]

omit [Fintype I] in
theorem products (A : Matrix I J ℝ) (a : K → I → ℝ) (b : K → J → ℝ)
    (ha : ∀ i j, A i j = ∑ k, a k i * b k j)
    (h : ∀ k, (∀ i, ∃ c : ℚ, a k i = c) ∨ (∀ j, ∃ c : ℚ, b k j = c)) :
    Stable A (Fintype.card K) := by
  intro f
  choose l r he using fun k => channel f (a k) (b k) (h k)
  let L := Matrix.of fun i k => l k i
  let R := Matrix.of fun k j => r k j
  have heq : A.map f = L*R := by
    ext i j
    simp only [map_apply,ha,map_sum,he,L,R,Matrix.mul_apply,Matrix.of_apply]
  rw [heq]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width L)

theorem span_bound (A : Matrix I J ℝ) (u : K → ℝ)
    (h : ∀ i j, ∃ c : K → ℚ, A i j = ∑ k, (c k:ℝ)*u k) :
    Stable A (A.rank * Fintype.card K) := by
  choose c hc using h
  obtain ⟨p,_,hp⟩ := spanning_rows A
  choose a ha using hp
  let l (v : Fin A.rank × K) (i : I) := a i v.1 * u v.2
  let r (v : Fin A.rank × K) (j : J) : ℝ := c (p v.1) j v.2
  rw [← Fintype.card_fin A.rank]
  rw [← Fintype.card_prod]
  refine products A l r (fun i j => ?_) (fun v => Or.inr (fun j => ⟨_,rfl⟩))
  rw [ha,Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [hc,sum_mul]
  exact sum_congr rfl fun v _ => by dsimp [l,r]; ring

omit [Fintype K] in
theorem rational (A : Matrix I J ℝ) (h : ∀ i j, ∃ c : ℚ, A i j = c) :
    Stable A A.rank := by
  have hb := span_bound A (fun _ : Fin 1 => (1:ℝ)) (by
    intro i j
    obtain ⟨c,hc⟩ := h i j
    exact ⟨fun _ => c,by simp [hc]⟩)
  simpa using hb

omit [Fintype K] [Fintype I] in
theorem rank_linear (a b : ℝ) (A B : Matrix I J ℝ) :
    (a • A + b • B).rank ≤ A.rank + B.rank := by
  have h : (a • A + b • B).mulVecLin.range ≤ A.mulVecLin.range ⊔ B.mulVecLin.range := by
    rintro _ ⟨x,rfl⟩
    rw [mulVecLin_apply,add_mulVec,smul_mulVec,smul_mulVec]
    exact Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem _ a ⟨x,rfl⟩,
      _,Submodule.smul_mem _ b ⟨x,rfl⟩,rfl⟩
  refine (Submodule.finrank_mono h).trans ?_
  exact (Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range).le

end TensorCuts.Change
