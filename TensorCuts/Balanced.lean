module

public import TensorCuts.Extra

/-!
# Balanced cuts with any number of longer blocks

Use r+1 blocks of M vertices, giving one extra vertex to the final
u blocks. The rank bound depends on the total number of missed edges.
-/

@[expose] public section

namespace TensorCuts.Masked.Balanced

open Finset

def vertices (r M u : ℕ) : Finset Vertex :=
  (range (r+1) ×ˢ range M) ∪ (Ico (r+1-u) (r+1) ×ˢ {M})

def extra (r M u : ℕ) : Finset (Vertex × Vertex) :=
  (vertices r M u ×ˢ vertices r M u).filter fun e =>
    e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2)

def within (r M u : ℕ) : Finset (extra r M u) :=
  univ.filter fun e => e.val.1.1 = e.val.2.1

variable {r M u b q v : ℕ}

theorem vertex_mem (p : Vertex) :
    p ∈ vertices r M u ↔ p.1 ≤ r ∧ (p.2 < M ∨ (r+1-u ≤ p.1 ∧ p.2 = M)) := by
  simp only [vertices,mem_union,mem_product,mem_range,mem_Ico,mem_singleton]
  omega

theorem extra_mem (e : Vertex × Vertex) :
    e ∈ extra r M u ↔ (e.1 ∈ vertices r M u ∧ e.2 ∈ vertices r M u) ∧
      (e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2)) := by
  simp [extra]

theorem extra_card (M : ℕ) (hu : u ≤ r) :
    (extra r M u).card = ((r+1)*M+u).choose 2 := by
  let W := vertices r M u
  let S : Finset (W × W) := univ.filter fun p =>
    p.1.val.1 < p.2.val.1 ∨ (p.1.val.1 = p.2.val.1 ∧ p.1.val.2 < p.2.val.2)
  have hc : S.card = (Fintype.card W).choose 2 := by
    apply half_pairs
    intro i j
    simp only [S,mem_filter,mem_univ,true_and,Ne,Subtype.ext_iff,Prod.ext_iff]
    omega
  have he : S.card = (extra r M u).card := by
    apply card_bij (fun p _ => (p.1.val,p.2.val))
    · intro p hp
      exact (extra_mem _).mpr ⟨⟨p.1.property,p.2.property⟩,(mem_filter.mp hp).2⟩
    · intro p _ z _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · rintro ⟨i,j⟩ h
      obtain ⟨⟨hi,hj⟩,hh⟩ := (extra_mem _).mp h
      exact ⟨(⟨i,hi⟩,⟨j,hj⟩),mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
  rw [← he,hc,Fintype.card_coe]
  have hd : Disjoint (range (r+1) ×ˢ range M) (Ico (r+1-u) (r+1) ×ˢ {M}) := by
    rw [disjoint_left]
    intro p hp h
    simp only [mem_product,mem_range,mem_Ico,mem_singleton] at hp h
    omega
  unfold W vertices
  rw [card_union_of_disjoint hd,card_product,card_product,card_range,
    card_range,Nat.card_Ico,card_singleton,mul_one]
  rw [show r+1-(r+1-u)=u by omega]


theorem within_bound (M : ℕ) (hu : u ≤ r) :
    (within r M u).card ≤ (r+1) * (pairs M).card + u*M := by
  let A := (range (r+1)) ×ˢ pairs M
  let B := Ico (r+1-u) (r+1) ×ˢ range M
  let g (e : extra r M u) := e.val
  let a (z : ℕ × Fin M × Fin M) := ((z.1,z.2.1.val),(z.1,z.2.2.val))
  let c (z : ℕ × ℕ) := ((z.1,z.2),(z.1,M))
  have hs : (within r M u).image g ⊆ (A.image a) ∪ B.image c := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have hh := (mem_filter.mp he).2
    have hx := (extra_mem _).mp e.property
    simp only [vertex_mem] at hx
    rw [mem_union]
    by_cases h : e.val.2.2 < M
    · left
      let x : Fin M := ⟨e.val.1.2,by omega⟩
      let y : Fin M := ⟨e.val.2.2,h⟩
      refine mem_image.mpr ⟨(e.val.1.1,x,y),?_,?_⟩
      · simp [A,pairs,x,y]
        omega
      · simp [a,g,x,y,Prod.ext_iff,hh]
    · right
      refine mem_image.mpr ⟨(e.val.1.1,e.val.1.2),?_,?_⟩
      · simp [B]
        omega
      · simp [c,g,Prod.ext_iff]
        omega
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_image_of_injective _ (show Function.Injective g from Subtype.val_injective)] at hc
  simpa [A,B,show r+1-(r+1-u)=u by omega] using hc


def serial (M : ℕ) (x : Vertex) := x.1 * (M+1) + x.2

theorem serial_lt {x y : Vertex} (hx : x ∈ vertices r M u)
    (h : x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) : serial M x < serial M y := by
  unfold serial
  rw [vertex_mem] at hx
  rcases h with h|⟨h,h'⟩
  · have hh := Nat.mul_le_mul_right (M+1) (show x.1 + 1 ≤ y.1 from h)
    rw [Nat.add_mul, one_mul] at hh
    omega
  · rw [h]
    omega

theorem lower (hu : u ≤ r) (hb : 0 < b) (hq : q = b*(2*r))
    (h : Lookup b q (extra r M u) v) :
    (extra r M u).card ≤ v + (pairs M).card + u*M/(r+1) := by
  obtain ⟨X,hx,hr⟩ := restrict_bank h
  let p (e : extra r M u) := e.val.1.1
  have hc (e : extra r M u) :
      p e + (if e ∈ within r M u then 0 else 1) ≤ e.val.2.1 := by
    have he := (extra_mem _).mp e.property
    simp only [p,within,mem_filter,mem_univ,true_and]
    split <;> omega
  have hh (i j : extra r M u) (hn : ¬ Mask (extra r M u) i j) :
      serial M j.val.1 < serial M i.val.1 ∧
        p j + (if j ∈ within r M u then 0 else 1) ≤ p i := by
    obtain ⟨⟨hi,_⟩,_⟩ := (extra_mem _).mp i.property
    obtain ⟨⟨hj,hj'⟩,hs⟩ := (extra_mem _).mp j.property
    have he : ¬(i.val.1.1 < j.val.2.1 ∨
        i.val.1.1 = j.val.2.1 ∧ i.val.1.2 < j.val.2.2) :=
      fun hu => hn ((extra_mem _).mpr ⟨⟨hi,hj'⟩,hu⟩)
    exact ⟨serial_lt hj (by omega),(hc j).trans (by unfold p; omega)⟩
  have ht (i : extra r M u) : i.val.2.1 ≤ r :=
    ((vertex_mem _).mp ((extra_mem _).mp i.property).1.2).1
  have hl := cut_capacity (a := b*(r+1)) hx (fun e => serial M e.val.1) p (within r M u) r
    (by rw [hq]; exact le_of_eq (by ring)) (fun e => (hc e).trans (ht e)) hh
  rw [Fintype.card_coe,Nat.mul_assoc] at hl
  have hc' := (Nat.le_of_mul_le_mul_left hl hb).trans (within_bound M hu)
  have he : ((extra r M u).card - X.rank - (pairs M).card) ≤ u*M/(r+1) := by
    rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm,Nat.mul_sub]
    omega
  omega

end TensorCuts.Masked.Balanced

end
