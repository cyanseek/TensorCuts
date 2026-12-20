module

public import TensorCuts.Causal

/-!
# Triangular lookup with a longer final block

Take r+1 blocks of M vertices and add one last vertex. Balanced cuts
give an integer lower bound even when the block sizes are unequal.
-/

@[expose] public section

namespace TensorCuts.Masked

open Finset

abbrev Vertex := ℕ × ℕ

def vertices (r M : ℕ) : Finset Vertex :=
  insert (r,M) (range (r+1) ×ˢ range M)

def extra (r M : ℕ) : Finset (Vertex × Vertex) :=
  (vertices r M ×ˢ vertices r M).filter fun e =>
    e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2)

def within (r M : ℕ) : Finset (extra r M) :=
  univ.filter fun e => e.val.1.1 = e.val.2.1

variable {r M b q v : ℕ}

theorem vertex_mem (p : Vertex) :
    p ∈ vertices r M ↔ p.1 ≤ r ∧ (p.2 < M ∨ (p.1 = r ∧ p.2 = M)) := by
  simp only [vertices,mem_insert,mem_product,mem_range,Prod.ext_iff]
  omega

theorem extra_mem (e : Vertex × Vertex) :
    e ∈ extra r M ↔ (e.1 ∈ vertices r M ∧ e.2 ∈ vertices r M) ∧
      (e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2)) := by
  simp [extra]

theorem extra_card (r M : ℕ) :
    (extra r M).card = ((r+1)*M+1).choose 2 := by
  let W := vertices r M
  let S : Finset (W × W) := univ.filter fun p =>
    p.1.val.1 < p.2.val.1 ∨ (p.1.val.1 = p.2.val.1 ∧ p.1.val.2 < p.2.val.2)
  have hc : S.card = (Fintype.card W).choose 2 := by
    apply half_pairs
    intro i j
    simp only [S,mem_filter,mem_univ,true_and,Ne,Subtype.ext_iff,Prod.ext_iff]
    omega
  have he : S.card = (extra r M).card := by
    apply card_bij (fun p _ => (p.1.val,p.2.val))
    · intro p hp
      exact (extra_mem _).mpr ⟨⟨p.1.property,p.2.property⟩,(mem_filter.mp hp).2⟩
    · intro p _ z _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · rintro ⟨i,j⟩ h
      obtain ⟨⟨hi,hj⟩,hh⟩ := (extra_mem _).mp h
      exact ⟨(⟨i,hi⟩,⟨j,hj⟩),mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
  rw [← he,hc,Fintype.card_coe]
  simp [W,vertices]

def innerEdge (r M : ℕ) (p : Fin (r+1) × pairs M) : extra r M :=
  ⟨((p.1.val,p.2.val.1.val),(p.1.val,p.2.val.2.val)),by
    exact (extra_mem _).mpr ⟨⟨(vertex_mem _).mpr ⟨Nat.lt_succ_iff.mp p.1.isLt,
        Or.inl p.2.val.1.isLt⟩,(vertex_mem _).mpr ⟨Nat.lt_succ_iff.mp p.1.isLt,
        Or.inl p.2.val.2.isLt⟩⟩,Or.inr ⟨rfl,pair_lt p.2⟩⟩⟩

def finalEdge (r M : ℕ) (x : Fin M) : extra r M :=
  ⟨((r,x.val),(r,M)),by
    exact (extra_mem _).mpr ⟨⟨(vertex_mem _).mpr ⟨le_rfl,Or.inl x.isLt⟩,
      (vertex_mem _).mpr ⟨le_rfl,Or.inr ⟨rfl,rfl⟩⟩⟩,Or.inr ⟨rfl,x.isLt⟩⟩⟩

theorem within_card (r M : ℕ) :
    (within r M).card = (r+1) * (pairs M).card + M := by
  have ha : Function.Injective (innerEdge r M) := by
    intro i j h
    simp only [innerEdge,Subtype.mk.injEq,Prod.mk.injEq] at h
    rw [Prod.ext_iff,Subtype.ext_iff,Prod.ext_iff]
    omega
  have hb : Function.Injective (finalEdge r M) := by
    intro i j h
    simp only [finalEdge,Subtype.mk.injEq,Prod.mk.injEq] at h
    omega
  have hd : Disjoint (univ.image (innerEdge r M)) (univ.image (finalEdge r M)) := by
    rw [disjoint_left]
    intro e he hf
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    obtain ⟨x,_,hx⟩ := mem_image.mp hf
    simp only [finalEdge,innerEdge,Subtype.mk.injEq,Prod.mk.injEq] at hx
    omega
  have hw : within r M = (univ.image (innerEdge r M)) ∪ (univ.image (finalEdge r M)) := by
    ext e
    rw [within,mem_filter,mem_union]
    constructor
    · rintro ⟨_,he⟩
      have hh := e.property
      have hx := (extra_mem _).mp hh
      simp only [vertex_mem] at hx
      by_cases hy : e.val.2.2 < M
      · let i : Fin (r+1) := ⟨e.val.1.1,by omega⟩
        let x : Fin M := ⟨e.val.1.2,by omega⟩
        let y : Fin M := ⟨e.val.2.2,hy⟩
        let g : pairs M := ⟨(x,y),mem_filter.mpr ⟨mem_univ _,show x<y by
          simp only [x,y,Fin.mk_lt_mk]; omega⟩⟩
        left
        refine mem_image.mpr ⟨(i,g),mem_univ _,?_⟩
        apply Subtype.ext
        simp [innerEdge,i,g,x,y,Prod.ext_iff,he]
      · right
        refine mem_image.mpr ⟨⟨e.val.1.2,by omega⟩,mem_univ _,?_⟩
        apply Subtype.ext
        simp [finalEdge,Prod.ext_iff]
        omega
    · rintro (ha|hb)
      · obtain ⟨p,_,rfl⟩ := mem_image.mp ha
        exact ⟨mem_univ _,rfl⟩
      · obtain ⟨p,_,rfl⟩ := mem_image.mp hb
        exact ⟨mem_univ _,rfl⟩
  rw [hw,card_union_of_disjoint hd,card_image_of_injective _ ha,card_image_of_injective _ hb]
  simp


def serial (M : ℕ) (x : Vertex) := x.1 * (M+1) + x.2

theorem serial_lt {x y : Vertex} (hx : x ∈ vertices r M)
    (h : x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) : serial M x < serial M y := by
  unfold serial
  rw [vertex_mem] at hx
  rcases h with h|⟨h,h'⟩
  · have hh := Nat.mul_le_mul_right (M+1) (show x.1 + 1 ≤ y.1 from h)
    rw [Nat.add_mul, one_mul] at hh
    omega
  · rw [h]
    omega

theorem extra_lower (hb : 0 < b) (hq : q = b*(2*r))
    (h : Lookup b q (extra r M) v) :
    (extra r M).card ≤ v + (pairs M).card + M/(r+1) := by
  obtain ⟨X,hx,hr⟩ := restrict_bank h
  let p (e : extra r M) := e.val.1.1
  have hc (e : extra r M) :
      p e + (if e ∈ within r M then 0 else 1) ≤ e.val.2.1 := by
    have he := (extra_mem _).mp e.property
    simp only [p,within,mem_filter,mem_univ,true_and]
    split <;> omega
  have hh (i j : extra r M) (hn : ¬ Mask (extra r M) i j) :
      serial M j.val.1 < serial M i.val.1 ∧
        p j + (if j ∈ within r M then 0 else 1) ≤ p i := by
    obtain ⟨⟨hi,_⟩,_⟩ := (extra_mem _).mp i.property
    obtain ⟨⟨hj,hj'⟩,hs⟩ := (extra_mem _).mp j.property
    have he : ¬(i.val.1.1 < j.val.2.1 ∨
        i.val.1.1 = j.val.2.1 ∧ i.val.1.2 < j.val.2.2) :=
      fun hu => hn ((extra_mem _).mpr ⟨⟨hi,hj'⟩,hu⟩)
    exact ⟨serial_lt hj (by omega),(hc j).trans (by unfold p; omega)⟩
  have ht (i : extra r M) : i.val.2.1 ≤ r :=
    ((vertex_mem _).mp ((extra_mem _).mp i.property).1.2).1
  have hl := cut_capacity (a := b*(r+1)) hx (fun e => serial M e.val.1) p (within r M) r
    (by rw [hq]; exact le_of_eq (by ring)) (fun e => (hc e).trans (ht e)) hh
  rw [within_card,Fintype.card_coe,Nat.mul_assoc] at hl
  have hc' := Nat.le_of_mul_le_mul_left hl hb
  have he : ((extra r M).card - X.rank - (pairs M).card) ≤ M/(r+1) := by
    rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm,Nat.mul_sub]
    omega
  omega

end TensorCuts.Masked

end
