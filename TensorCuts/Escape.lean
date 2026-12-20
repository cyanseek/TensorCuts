module

public import TensorCuts.Levels

/-!
# The obstruction to a bounded labeling

A vertex clears at round zero when it has no missing entries. At the
next round all outgoing missing entries must lead to cleared vertices.
Vertices that cannot clear within the bit budget supply a kernel vector.
-/

@[expose] public section

namespace TensorCuts.Masked

open Finset Matrix TensorCuts.Filtering

variable {V : Type} {b q : ℕ} {H : V → V → Prop}

def Clear (H : V → V → Prop) : ℕ → V → Prop
  | 0, i => ∀ j, H i j
  | n+1, i => ∀ j, ¬ H i j → Clear H n j

theorem clear_step {n : ℕ} {i : V} (h : Clear H n i) : Clear H (n+1) i := by
  induction n generalizing i with
  | zero =>
    change ∀ j, H i j at h
    change ∀ j, ¬ H i j → Clear H 0 j
    exact fun j hj => (hj (h j)).elim
  | succ n ih =>
    rw [Clear] at h ⊢
    exact fun j hj => ih (h j hj)

theorem clear_mono {n m : ℕ} {i : V} (h : Clear H n i) (hle : n ≤ m) :
    Clear H m i := by
  induction hle with
  | refl => exact h
  | step _ ih => exact clear_step ih

theorem clear_of_children {i : V} {m : ℕ}
    (h : ∀ j, ¬ H i j → ∃ n, n < m ∧ Clear H n j) : Clear H m i := by
  cases m with
  | zero =>
    rw [Clear]
    intro j
    by_contra he
    obtain ⟨n,hn,_⟩ := h j he
    omega
  | succ m =>
    rw [Clear]
    intro j hj
    obtain ⟨n,hn,hc⟩ := h j hj
    exact clear_mono hc (by omega)

def Good (b q : ℕ) (H : V → V → Prop) (i : V) := ∃ n, b*n < q ∧ Clear H n i

theorem minimal_levels (b q : ℕ) (H : V → V → Prop) :
    ∃ f : V → ℕ, ∀ i, Good b q H i →
      (b*f i < q ∧ Clear H (f i) i) ∧
      ∀ n, b*n < q → Clear H n i → f i ≤ n := by
  classical
  refine ⟨fun i => if h : Good b q H i then Nat.find h else 0, ?_⟩
  intro i hi
  simp only [dite_eq_left hi]
  exact ⟨Nat.find_spec hi, fun n hn hc => Nat.find_min' hi ⟨hn,hc⟩⟩

theorem label_of_good (h : ∀ i, Good b q H i) : Levels b q H := by
  obtain ⟨f,hf⟩ := minimal_levels b q H
  refine ⟨f, fun i => (hf i (h i)).1.1, ?_⟩
  intro i j hj
  obtain ⟨hp,hc⟩ := (hf i (h i)).1
  cases he : f i with
  | zero =>
    rw [he, Clear] at hc
    exact (hj (hc j)).elim
  | succ m =>
    rw [he, Clear] at hc
    rw [he, Nat.mul_succ] at hp
    exact Nat.lt_succ_of_le ((hf j (h j)).2 m (by omega) (hc j hj))

/-- A zero exponent is present. Every unwrapped coordinate has an
allowed cancelling coordinate requiring at most b extra fractional bits. -/
def Escape (b q : ℕ) (H : V → V → Prop) : Prop :=
  ∃ u : V → ℕ, (∃ z, u z = 0) ∧
    ∀ i, u i = q ∨ ∃ j, ¬ H i j ∧ u j ≤ u i + b


theorem escape_of_no_levels [Fintype V] (hn : ¬ Levels b q H) :
    Escape b q H := by
  classical
  obtain ⟨f,hf⟩ := minimal_levels b q H
  let u (i : V) := if Good b q H i then q - b*f i else 0
  have hz : ∃ z, ¬ Good b q H z := by
    by_contra! h
    exact hn (label_of_good h)
  obtain ⟨z,hz⟩ := hz
  refine ⟨u, ⟨z, by simp [u, hz]⟩, ?_⟩
  intro i
  by_contra! hx
  have hg (j : V) (hj : ¬ H i j) : Good b q H j := by
    by_contra hh
    have h0 : u j = 0 := by simp [u, hh]
    have h1 := hx.2 j hj
    omega
  let S := univ.filter fun j => ¬ H i j
  let m := S.sup fun j => f j + 1
  have hu : u i ≤ q := by unfold u; split <;> omega
  have hm : b*m + u i < q := by
    by_cases hs : S.Nonempty
    · obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup S hs (fun j => f j + 1)
      change m = f j + 1 at hmax
      have h1 := (mem_filter.mp hj).2
      have h2 := hx.2 j h1
      rw [hmax, Nat.mul_succ]
      rw [show u j = q - b*f j from ite_eq_left (hg j h1)] at h2
      omega
    · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hs
      have h0 : m = 0 := by simp [m, he]
      rw [h0, Nat.mul_zero]
      omega
  have hc : Clear H m i := by
    apply clear_of_children
    intro j hj
    have hj' : j ∈ S := mem_filter.mpr ⟨mem_univ _, hj⟩
    exact ⟨f j, Finset.le_sup (f := fun k => f k + 1) hj', (hf j (hg j hj)).1.2⟩
  have hi : Good b q H i := ⟨m, by omega, hc⟩
  have hle := Nat.mul_le_mul_left b ((hf i hi).2 m (by omega) hc)
  have he : u i = q - b*f i := ite_eq_left hi
  omega

end TensorCuts.Masked

end
