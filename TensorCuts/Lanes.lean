module

public import TensorCuts.Balanced

/-!
# Allocating extra paths by groups of consecutive residues

Each full group gives one additional path per larger block. The tail
group gives the excess of its length plus u over the number of blocks.
-/

@[expose] public section

namespace TensorCuts.Masked.Balanced

open Finset

variable {r M u : ℕ}

abbrev Lane (r M u : ℕ) :=
  (Fin (M/(r+1)) × Fin u) ⊕ Fin (M%(r+1)+u-(r+1))

def base (k : Lane r M u) := Sum.elim
  (fun p => p.1.val*(r+1)) (fun _ => M/(r+1)*(r+1)) k

def span (k : Lane r M u) := Sum.elim (fun _ => r+1) (fun _ => M%(r+1)) k

def lane (k : Lane r M u) := Sum.elim (fun p => p.2.val) (fun i => i.val) k

theorem lane_card (r M u : ℕ) : Fintype.card (Lane r M u) =
    M/(r+1)*u + (M%(r+1)+u-(r+1)) := by simp [Lane]

theorem shape (hu : u ≤ r) (k : Lane r M u) :
    base k + span k ≤ M ∧ span k ≤ r+1 ∧ r+1-u + lane k < span k := by
  have hh := Nat.div_add_mod M (r+1)
  rw [Nat.mul_comm] at hh
  have hm := Nat.mod_lt M (show 0 < r+1 by omega)
  rcases k with ⟨i,j⟩|t
  · have hs := Nat.mul_le_mul_right (r+1) (show i.val+1 ≤ M/(r+1) from i.isLt)
    rw [Nat.add_mul,one_mul] at hs
    simp only [base,span,lane,Sum.elim_inl]
    omega
  · simp only [base,span,lane,Sum.elim_inr]
    omega

theorem overlap (i j : Lane r M u) (hi : base i < base j + span j)
    (hj : base j < base i + span i) :
    base i = base j ∧ span i = span j ∧ (lane i = lane j → i = j) := by
  have hgap (x y : ℕ) (h : x < y) : x*(r+1)+(r+1) ≤ y*(r+1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right (r+1) h
  rcases i with ⟨i,a⟩|i <;> rcases j with ⟨j,c⟩|j
  · simp only [base,span,lane,Sum.elim_inl,Sum.inl.injEq,Prod.mk.injEq] at *
    have he : i.val = j.val := by
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact (not_le_of_gt hj (hgap _ _ h)).elim
      · exact h
      · exact (not_le_of_gt hi (hgap _ _ h)).elim
    exact ⟨by rw [he],trivial,fun h => ⟨Fin.ext he,Fin.ext h⟩⟩
  · exact (not_le_of_gt hj (hgap _ _ i.isLt)).elim
  · exact (not_le_of_gt hi (hgap _ _ j.isLt)).elim
  · exact ⟨rfl,rfl,fun h => congrArg Sum.inr (Fin.ext h)⟩

/-- Edge at position t. The parameters e,z,d,i give the number of small
blocks, the initial residue, group length, and the path inside its group. -/
def slot (e z d i t : ℕ) : Vertex × Vertex :=
  if t < e+i then ((t,z+i-(t-e)),(t+1,z+i-(t+1-e)))
  else if t < e+i+d then
    ((e+i,z+t-(e+i)),(e+i,z+t-(e+i)+1))
  else if t < 2*d then
    ((t-d,z+2*d+i+e-t),(t-d+1,z+2*d+i+e-t-1))
  else if t % 2 = 0 then
    ((t/2,z+e+i),(t/2,z+e+i+1))
  else ((t/2,z+e+i+1),(t/2+1,z+e+i))

def fresh (k : Lane r M u) (t : Fin (2*r+1)) :=
  slot (r+1-u) (base k) (span k) (lane k) t.val

theorem slot_mem {z d i t : ℕ} (hu : u ≤ r) (ht : t < 2*r+1)
    (h : z+d ≤ M ∧ d ≤ r+1 ∧ r+1-u+i < d) :
    slot (r+1-u) z d i t ∈ extra r M u := by
  simp only [slot,extra_mem,vertex_mem]
  split_ifs <;> simp <;> omega

theorem slot_min {e z d i t : ℕ} (h : e+i < d) :
    z ≤ min (slot e z d i t).1.2 (slot e z d i t).2.2 ∧
    min (slot e z d i t).1.2 (slot e z d i t).2.2 < z+d := by
  unfold slot
  split_ifs <;> simp <;> omega

theorem slot_type {e z d i t : ℕ} (h : e+i < d) :
    let p := slot e z d i t
    (p.1.1 = p.2.1 → e ≤ p.1.1 ∧ p.2.2 = p.1.2+1) ∧
    (p.1.1 ≠ p.2.1 → p.1.2 ≤ p.2.2+1 ∧ (p.1.1 < e → p.1.2 = p.2.2)) := by
  simp only [slot]
  split_ifs <;> simp <;> omega

set_option maxHeartbeats 800000 in
theorem slot_inj {e z d i j t v : ℕ} (hi : e+i < d) (hj : e+j < d)
    (he : slot e z d i t = slot e z d j v) : i = j ∧ t = v := by
  unfold slot at he
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega

set_option maxHeartbeats 800000 in
theorem slot_join {e z d i t : ℕ} (hi : e+i < d) :
    (slot e z d i (t+1)).1 = (slot e z d i t).2 := by
  unfold slot
  split_ifs <;> simp <;> omega


theorem fresh_inj (hu : u ≤ r) (k j : Lane r M u) (t v : Fin (2*r+1))
    (he : fresh k t = fresh j v) : k = j ∧ t = v := by
  have hi := (shape hu k).2.2
  have hj := (shape hu j).2.2
  have h1 := slot_min (t := t.val) (z := base k) hi
  have h2 := slot_min (t := v.val) (z := base j) hj
  unfold fresh at he
  rw [he] at h1
  obtain ⟨hb,hs,hp⟩ := overlap k j (h1.1.trans_lt h2.2) (h2.1.trans_lt h1.2)
  rw [hb,hs] at he
  rw [hs] at hi
  have h := slot_inj hi hj he
  exact ⟨hp h.1,Fin.ext h.2⟩

end TensorCuts.Masked.Balanced

end
