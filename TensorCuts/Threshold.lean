module

public import TensorCuts.Packing

/-!
# A threshold dual for a whole block

Each prefix capacity after one simultaneous operation is the minimum
of the old prefix capacity plus a crossing count. The result makes
no linearity assumption on the circuit.
-/

@[expose] public section

namespace TensorCuts.Routing

def crossing (b : List Wire) (i j : ℕ) :=
  b.countP fun w => decide (i < w.src ∧ w.dst ≤ j)

theorem cross_cons (w : Wire) (b : List Wire) (i j : ℕ) :
    crossing (w :: b) i j =
      crossing b i j + if i < w.src ∧ w.dst ≤ j then 1 else 0 := by
  simp [crossing, List.countP_cons]

theorem cross_anti (b : List Wire) {i k : ℕ} (h : i ≤ k) (j : ℕ) :
    crossing b k j ≤ crossing b i j := by
  induction b with
  | nil => exact le_rfl
  | cons w b ih =>
    rw [cross_cons, cross_cons]
    split_ifs <;> omega

private theorem one_back (v : ℕ → ℕ) (w : Wire) {j k B : ℕ}
    (jk : j ≤ k) (kb : k ≤ B) (wb : w.src ≤ B) :
    ∃ i, k ≤ i ∧ i ≤ B ∧
      v i + (if i < w.src ∧ w.dst ≤ j then 1 else 0) ≤ step v w k := by
  by_cases live : w.dst ≤ k ∧ k < w.src
  · rw [step, ite_eq_left live]
    by_cases a : v k + 1 ≤ v w.src
    · exact ⟨k, le_rfl, kb, by split <;> omega⟩
    · exact ⟨w.src, live.2.le, wb, by split <;> omega⟩
  · exact ⟨k, le_rfl, kb, by rw [step, ite_eq_right live]; split <;> omega⟩

/-- Backward reconstruction, retaining only the endpoints of the block. -/
theorem block_lower (v : ℕ → ℕ) {b : List Wire} {j B : ℕ} (jb : j ≤ B)
    (ok : ∀ w ∈ b, w.src ≤ B) :
    ∃ i, j ≤ i ∧ i ≤ B ∧ v i + crossing b i j ≤ b.foldl step v j := by
  induction b generalizing v with
  | nil => exact ⟨j, le_rfl, jb, le_rfl⟩
  | cons w b ih =>
    obtain ⟨k, jk, kb, tail⟩ := ih (step v w) (fun a ha => ok a (by simp [ha]))
    obtain ⟨i, ki, ib, bound⟩ := one_back v w jk kb (ok w (by simp))
    refine ⟨i, jk.trans ki, ib, ?_⟩
    have := cross_anti b ki j
    rw [cross_cons, List.foldl_cons]
    omega


theorem step_mono {v : ℕ → ℕ} (mono : Monotone v) (w : Wire) : Monotone (step v w) := by
  intro i j h
  have hm := mono h
  have hs : i ≤ w.src → v i ≤ v w.src := fun e => mono e
  have ht : w.src ≤ j → v w.src ≤ v j := fun e => mono e
  rw [step, step]
  split_ifs <;> omega

theorem fold_mono {v : ℕ → ℕ} (mono : Monotone v) (b : List Wire) :
    Monotone (b.foldl step v) := by
  induction b generalizing v with
  | nil => exact mono
  | cons w _ ih => exact ih (step_mono mono w)

private theorem fold_high (v : ℕ → ℕ) (b : List Wire) {j : ℕ}
    (hi : ∀ w ∈ b, j < w.dst) : b.foldl step v j = v j := by
  induction b generalizing v with
  | nil => rfl
  | cons w b ih =>
    have := hi w (by simp)
    rw [List.foldl_cons, ih (step v w) (fun z hz => hi z (by simp [hz])), step,
      ite_eq_right (by omega)]

theorem block_upper {v : ℕ → ℕ} (mono : Monotone v) {b : List Wire}
    (ord : Ordered b) {j i : ℕ} (ji : j ≤ i) :
    b.foldl step v j ≤ v i + crossing b i j := by
  induction b generalizing v with
  | nil => exact mono ji
  | cons w b ih =>
    obtain ⟨h, hb⟩ := List.pairwise_cons.mp ord
    by_cases live : w.dst ≤ j
    · have bd := ih (step_mono mono w) hb
      rw [List.foldl_cons, cross_cons]
      refine bd.trans ?_
      rw [step]
      split_ifs <;> omega
    · have hi : ∀ a ∈ w :: b, j < a.dst := by
        intro a ha
        rcases List.mem_cons.mp ha with e | m
        · subst a
          omega
        · exact (lt_of_not_ge live).trans_le (h a m)
      rw [fold_high v _ hi]
      exact (mono ji).trans (Nat.le_add_right _ _)

/-- Both sides are witnesses. Any proposed threshold is an upper
bound, and some threshold gives the exact value. -/
theorem block_dual {v : ℕ → ℕ} (mono : Monotone v) {b : List Wire}
    (ord : Ordered b) {j B : ℕ} (jb : j ≤ B) (ok : ∀ w ∈ b, w.src ≤ B) :
    ∃ i, j ≤ i ∧ i ≤ B ∧ b.foldl step v j = v i + crossing b i j ∧
      ∀ k, j ≤ k → b.foldl step v j ≤ v k + crossing b k j := by
  obtain ⟨i, ji, ib, lo⟩ := block_lower v jb ok
  exact ⟨i, ji, ib, le_antisymm (block_upper mono ord ji) lo,
    fun _ h => block_upper mono ord h⟩

end TensorCuts.Routing

end
