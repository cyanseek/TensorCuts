module

public import TensorCuts.Paths

/-!
# Exact widths for a family of triangular masks

Partition the ordered endpoints into r+1 blocks of equal size M.
Use one path per ordered pair of residues x<y, alternating an edge
inside a block with an edge to the next block. Cuts between the blocks
give a matching lower bound when q = 2 r b.
-/

@[expose] public section

namespace TensorCuts.Masked

open Finset

abbrev Node (r M : ℕ) := Fin (r+1) × Fin M

def causal (r M : ℕ) : Finset (Node r M × Node r M) :=
  univ.filter fun p => p.1.1 < p.2.1 ∨ (p.1.1 = p.2.1 ∧ p.1.2 < p.2.2)

def pairs (M : ℕ) : Finset (Fin M × Fin M) :=
  univ.filter fun p => p.1 < p.2

variable {r M b q v : ℕ}

theorem causal_mem (p : Node r M × Node r M) :
    p ∈ causal r M ↔ p.1.1 < p.2.1 ∨ (p.1.1 = p.2.1 ∧ p.1.2 < p.2.2) := by
  simp [causal]

theorem pair_lt (g : pairs M) : g.val.1 < g.val.2 :=
  (mem_filter.mp g.property).2

def internal (r M : ℕ) : Finset (causal r M) :=
  univ.filter fun e => e.val.1.1 = e.val.2.1

theorem internal_card (r M : ℕ) :
    (internal r M).card = (r+1) * (pairs M).card := by
  let f (e : causal r M) : Fin (r+1) × (Fin M × Fin M) :=
    (e.val.1.1,e.val.1.2,e.val.2.2)
  have he : (internal r M).card =
      ((univ : Finset (Fin (r+1))) ×ˢ pairs M).card := by
    apply Finset.card_bij (fun e _ => f e)
    · intro e he
      have hh := (mem_filter.mp he).2
      have hx := (causal_mem _).mp e.property
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by simp [f]; omega⟩⟩
    · intro e he z hz eq
      have hi := (mem_filter.mp he).2
      have hj := (mem_filter.mp hz).2
      simp only [f,Prod.mk.injEq] at eq
      apply Subtype.ext
      rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
      exact ⟨⟨eq.1,eq.2.1⟩,⟨hi.symm.trans (eq.1.trans hj), eq.2.2⟩⟩
    · rintro ⟨i,x,y⟩ h
      have hx : x < y := (mem_filter.mp (mem_product.mp h).2).2
      let e : causal r M := ⟨((i,x),(i,y)),(causal_mem _).mpr (Or.inr ⟨rfl,hx⟩)⟩
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  simpa using he

def index (i : Node r M) := i.1.val * M + i.2.val

theorem earlier {i j : Node r M} (h : i.1 < j.1 ∨ (i.1 = j.1 ∧ i.2 < j.2)) :
    index i < index j := by
  unfold index
  rcases h with h|⟨h,h'⟩
  · have hh := Nat.mul_le_mul_right M (show i.1.val + 1 ≤ j.1.val from h)
    rw [Nat.add_mul, one_mul] at hh
    omega
  · rw [h]
    omega

theorem hole_order (e z : causal r M) (h : ¬ Mask (causal r M) e z) :
    z.val.2.1 ≤ e.val.1.1 ∧ index z.val.1 < index e.val.1 := by
  have hn : ¬(e.val.1.1 < z.val.2.1 ∨
      (e.val.1.1 = z.val.2.1 ∧ e.val.1.2 < z.val.2.2)) :=
    fun hc => h ((causal_mem _).mpr hc)
  have hz := (causal_mem _).mp z.property
  exact ⟨by omega,earlier (by omega)⟩


theorem causal_lower (hb : 0 < b) (hq : q = b*(2*r))
    (h : Lookup b q (causal r M) v) :
    (causal r M).card ≤ v + (pairs M).card := by
  obtain ⟨X,hx,hr⟩ := restrict_bank h
  let p (e : causal r M) := e.val.1.1.val
  have hc (e : causal r M) :
      p e + (if e ∈ internal r M then 0 else 1) ≤ e.val.2.1.val := by
    have he := (causal_mem _).mp e.property
    simp only [p,internal,mem_filter,mem_univ,true_and]
    split <;> omega
  have hh := cut_capacity (a := b*(r+1)) hx (fun e => index e.val.1) p (internal r M) r
    (by rw [hq]; exact le_of_eq (by ring))
    (fun i => (hc i).trans (by omega))
    (fun i j h => ⟨(hole_order i j h).2,(hc j).trans (hole_order i j h).1⟩)
  rw [internal_card, Fintype.card_coe, ← Nat.mul_assoc] at hh
  have hle := Nat.le_of_mul_le_mul_left hh (by positivity)
  omega

def weave (r M : ℕ) (e : pairs M × Fin (2*r+1)) : causal r M :=
  let k := e.2.val / 2
  if h : e.2.val % 2 = 0 then
    ⟨((⟨k,by unfold k; omega⟩,e.1.val.1),(⟨k,by unfold k; omega⟩,e.1.val.2)),
      (causal_mem _).mpr (Or.inr ⟨rfl,pair_lt e.1⟩)⟩
  else
    ⟨((⟨k,by unfold k; omega⟩,e.1.val.2),(⟨k+1,by unfold k; omega⟩,e.1.val.1)),
      (causal_mem _).mpr (Or.inl (by exact Nat.lt_succ_self k))⟩

theorem weave_injective (r M : ℕ) : Function.Injective (weave r M) := by
  rintro ⟨g,t⟩ ⟨h,u⟩ he
  simp only [weave, Subtype.ext_iff] at he
  split at he <;> split at he <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at he
  all_goals
    rw [Prod.mk.injEq, Subtype.ext_iff, Prod.ext_iff]
    omega

theorem weave_hole (g : pairs M) (t : Fin (2*r)) :
    ¬ Mask (causal r M) (weave r M (g,t.succ)) (weave r M (g,t.castSucc)) := by
  unfold Mask Visible
  rw [causal_mem]
  simp only [weave,Fin.val_succ,Fin.val_castSucc]
  split <;> split <;> simp only [Fin.mk.injEq, Fin.mk_lt_mk] <;> omega

theorem causal_upper (r M : ℕ) (hq : q ≤ b*(2*r)) :
    ∃ v, Lookup b q (causal r M) v ∧ v + (pairs M).card ≤ (causal r M).card := by
  simpa using pack (weave r M) (weave_injective r M) weave_hole hq

theorem causal_optimal (r M : ℕ) (hb : 0 < b) (hq : q = b*(2*r)) :
    (∃ v, Lookup b q (causal r M) v ∧ v + (pairs M).card = (causal r M).card) ∧
    ∀ u, Lookup b q (causal r M) u → (causal r M).card ≤ u + (pairs M).card := by
  obtain ⟨v,hv,hl⟩ := causal_upper r M hq.le
  exact ⟨⟨v,hv,le_antisymm hl (causal_lower hb hq hv)⟩,fun _ h => causal_lower hb hq h⟩


theorem half_pairs {A : Type} [Fintype A] [DecidableEq A] (S : Finset (A × A))
    (h : ∀ i j, (i,j) ∈ S ↔ i ≠ j ∧ (j,i) ∉ S) :
    S.card = (Fintype.card A).choose 2 := by
  have hd : Disjoint S (S.image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ he hx
    obtain ⟨⟨u,v⟩,hu,heq⟩ := mem_image.mp hx
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    exact (h i j).mp he |>.2 (by simpa [heq.1,heq.2] using hu)
  have hu : S ∪ S.image Prod.swap = (univ : Finset A).offDiag := by
    ext ⟨i,j⟩
    simp only [mem_union, mem_image, mem_offDiag, mem_univ, true_and]
    constructor
    · rintro (he|⟨⟨a,c⟩,ha,eq⟩)
      · exact ((h i j).mp he).1
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at eq
        simpa [eq.1,eq.2] using ((h a c).mp ha).1.symm
    · intro hn
      by_cases he : (j,i) ∈ S
      · exact Or.inr ⟨(j,i),he,rfl⟩
      · exact Or.inl ((h i j).mpr ⟨hn,he⟩)
  have he := congrArg Finset.card hu
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,
    offDiag_card,card_univ] at he
  rw [Nat.choose_two_right, Nat.mul_sub, Nat.mul_one]
  omega

theorem pairs_card (M : ℕ) : (pairs M).card = M.choose 2 := by
  rw [half_pairs, Fintype.card_fin]
  intro i j
  simp only [pairs,mem_filter,mem_univ,true_and]
  omega

theorem causal_card (r M : ℕ) : (causal r M).card = ((r+1)*M).choose 2 := by
  rw [half_pairs, Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  intro i j
  simp only [causal_mem,Ne,Prod.ext_iff]
  omega

theorem causal_formula (r M : ℕ) (hb : 0 < b) (hq : q = b*(2*r)) :
    Lookup b q (causal r M) (((r+1)*M).choose 2 - M.choose 2) ∧
      ∀ v, Lookup b q (causal r M) v → ((r+1)*M).choose 2 - M.choose 2 ≤ v := by
  obtain ⟨⟨v,hv,h⟩,hl⟩ := causal_optimal r M hb hq
  rw [pairs_card,causal_card] at h
  constructor
  · rwa [show ((r+1)*M).choose 2 - M.choose 2 = v by omega]
  · intro u hu
    have hh := hl u hu
    rw [causal_card,pairs_card] at hh
    omega

end TensorCuts.Masked

end
