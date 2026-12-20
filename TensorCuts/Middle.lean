module

public import TensorCuts.Causal

/-!
# Exact width on every triangular mask when b is at least q

The vertices are m left endpoints followed by n right endpoints,
where n ≤ m ≤ n+1. The m n crossing intervals give a rectangle lower
bound. Match each interval outside the rectangle to a distinct crossing
interval to attain the bound.
-/

@[expose] public section

namespace TensorCuts.Masked

open Finset

def triangle (N : ℕ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun p => p.1 < p.2

def middle (m n : ℕ) : Finset (ℕ × ℕ) := range m ×ˢ Ico m (m+n)

def rest (m n : ℕ) : Finset (ℕ × ℕ) := triangle (m+n) \ middle m n

variable {m n b q v : ℕ}

theorem triangle_mem (p : ℕ × ℕ) (N : ℕ) :
    p ∈ triangle N ↔ p.1 < p.2 ∧ p.2 < N := by
  simp only [triangle, mem_filter, mem_product,mem_range]
  omega

theorem middle_mem (p : ℕ × ℕ) (m n : ℕ) :
    p ∈ middle m n ↔ p.1 < m ∧ m ≤ p.2 ∧ p.2 < m+n := by
  simp [middle]

theorem middle_card (m n : ℕ) : (middle m n).card = m*n := by
  simp [middle]

theorem middle_sub (m n : ℕ) : middle m n ⊆ triangle (m+n) := by
  intro p hp
  rw [middle_mem] at hp
  rw [triangle_mem]
  omega

theorem triangle_lower (hq : 1 ≤ q) (h : Lookup b q (triangle (m+n)) v) :
    m*n ≤ v := by
  rw [← middle_card]
  apply rectangle hq h (middle_sub m n)
  intro p z
  obtain ⟨hp,_,_⟩ := (middle_mem _ _ _).mp p.property
  obtain ⟨_,hz⟩ := (middle_mem _ _ _).mp z.property
  exact (middle_mem _ _ _).mpr ⟨hp,hz⟩

theorem rest_info (e : rest m n) :
    e.val.1 < e.val.2 ∧ e.val.2 < m+n ∧ (e.val.2 < m ∨ m ≤ e.val.1) := by
  have h1 := (triangle_mem _ _).mp (mem_sdiff.mp e.property).1
  have h2 : ¬ (e.val.1 < m ∧ m ≤ e.val.2 ∧ e.val.2 < m+n) :=
    fun h => (mem_sdiff.mp e.property).2 ((middle_mem _ _ _).mpr h)
  omega

def mate (e : rest m n) : ℕ × ℕ :=
  if e.val.2 < m then (e.val.2,m+n-1-e.val.1)
  else (m+n-1-e.val.2,e.val.1)

theorem mate_mem (hm : n ≤ m) (hn : m ≤ n+1) (e : rest m n) : mate e ∈ middle m n := by
  have he := rest_info e
  rw [middle_mem]
  unfold mate
  split <;> simp only <;> omega

theorem mate_injective :
    Function.Injective (mate (m := m) (n := n)) := by
  intro p z eq
  have hp := rest_info p
  have hz := rest_info z
  rw [Subtype.ext_iff,Prod.ext_iff]
  unfold mate at eq
  split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq <;> omega


def link (hm : n ≤ m) (hn : m ≤ n+1) (w : rest m n × Fin 2) : triangle (m+n) :=
  if w.2.val = 0 ↔ w.1.val.2 < m then
    ⟨w.1.val,(mem_sdiff.mp w.1.property).1⟩
  else ⟨mate w.1,middle_sub m n (mate_mem hm hn w.1)⟩

theorem link_injective (hm : n ≤ m) (hn : m ≤ n+1) : Function.Injective (link hm hn) := by
  rintro ⟨e,i⟩ ⟨z,j⟩ he
  have hp : e.val ∉ middle m n := (mem_sdiff.mp e.property).2
  have hz : z.val ∉ middle m n := (mem_sdiff.mp z.property).2
  rw [Prod.mk.injEq]
  simp only [link] at he
  split at he <;> split at he <;> simp only [Subtype.mk.injEq] at he
  · have heq : e = z := Subtype.ext he
    subst z
    exact ⟨rfl, by omega⟩
  · exact (hp (he.symm ▸ mate_mem hm hn z)).elim
  · exact (hz (he ▸ mate_mem hm hn e)).elim
  · have heq := mate_injective he
    subst z
    exact ⟨rfl, by omega⟩

theorem link_hole (hm : n ≤ m) (hn : m ≤ n+1) (e : rest m n) (t : Fin 1) :
    ¬ Mask (triangle (m+n)) (link hm hn (e,t.succ)) (link hm hn (e,t.castSucc)) := by
  have hh := rest_info e
  unfold Mask Visible
  rw [triangle_mem]
  by_cases he : e.val.2 < m <;>
    simp [link,mate,he]

theorem triangle_optimal (hm : n ≤ m) (hn : m ≤ n+1) (hq : 1 ≤ q) (hb : q ≤ b) :
    Lookup b q (triangle (m+n)) (m*n) ∧
      ∀ v, Lookup b q (triangle (m+n)) v → m*n ≤ v := by
  obtain ⟨v,hv,hr⟩ := pack (s := 1) (link hm hn) (link_injective hm hn)
    (link_hole hm hn) (show q ≤ b*1 by omega)
  rw [Fintype.card_coe,rest,card_sdiff_of_subset (middle_sub m n),middle_card] at hr
  have hl := triangle_lower hq hv
  have hu : m*n = v := by omega
  exact ⟨hu.symm ▸ hv, fun _ h => triangle_lower hq h⟩

end TensorCuts.Masked

end
