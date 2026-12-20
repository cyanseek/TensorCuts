module

public import TensorCuts.Lookup

/-!
# A first-saving criterion in terms of the distinct nonempty rows

Order the row neighborhoods by the smallest level of any of their
edges. The order forces containment. Conversely, count strict supersets
to obtain a feasible labeling whenever the number of rows permits it.
-/

@[expose] public section

namespace TensorCuts.Masked

open Finset

variable {I J : Type} [DecidableEq I] [DecidableEq J]
variable {b q : ℕ} {E : Finset (I × J)}

def rowSet (E : Finset (I × J)) (e : E) : Finset J :=
  (E.filter fun p => p.1 = e.val.1).image Prod.snd

def rows (E : Finset (I × J)) : Finset (Finset J) := univ.image (rowSet E)

def Nested (E : Finset (I × J)) : Prop :=
  ∀ A ∈ rows E, ∀ B ∈ rows E, A ⊆ B ∨ B ⊆ A

theorem mem_rowSet (e : E) (j : J) : j ∈ rowSet E e ↔ (e.val.1,j) ∈ E := by
  simp only [rowSet, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨i,l⟩,⟨h,hi⟩,hl⟩
    change i = _ at hi
    change l = j at hl
    simpa [hi, hl] using h
  · exact fun h => ⟨_,⟨h,rfl⟩,rfl⟩

theorem edge_row (e : E) : rowSet E e ∈ rows E :=
  mem_image.mpr ⟨e,mem_univ _,rfl⟩

theorem row_self (e : E) : e.val.2 ∈ rowSet E e :=
  (mem_rowSet _ _).mpr e.property

theorem row_minimum (f : E → ℕ) :
    ∃ p : (A : rows E) → E, ∀ A, rowSet E (p A) = A.val ∧
      ∀ e, rowSet E e = A.val → f (p A) ≤ f e := by
  classical
  have hx (A : rows E) : ∃ e, rowSet E e = A.val ∧
      ∀ z, rowSet E z = A.val → f e ≤ f z := by
    obtain ⟨x,_,he⟩ := mem_image.mp A.property
    let F := univ.filter fun z => rowSet E z = A.val
    have hF : F.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    obtain ⟨e,he',hl⟩ := Finset.exists_min_image F f hF
    exact ⟨e,(mem_filter.mp he').2,fun z hz => hl z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
  choose p hp using hx
  exact ⟨p,hp⟩

theorem nested_of_levels (hq : 1 ≤ q) (lev : Levels b q (Mask E)) :
    Nested E ∧ b*((rows E).card - 1) < q := by
  obtain ⟨f,hf,hh⟩ := lev
  obtain ⟨p,hp⟩ := row_minimum f
  let g (A : rows E) := f (p A)
  have hsub (A B : rows E) (hg : g A ≤ g B) : B.val ⊆ A.val := by
    intro j hj
    rw [← (hp A).1, mem_rowSet]
    rw [← (hp B).1, mem_rowSet] at hj
    let z : E := ⟨((p B).val.1,j),hj⟩
    have hz : rowSet E z = B.val := (hp B).1
    by_contra hn
    exact (not_lt_of_ge (hg.trans ((hp B).2 z hz))) (hh (p A) z hn)
  constructor
  · intro A ha B hb
    rcases le_total (g ⟨A,ha⟩) (g ⟨B,hb⟩) with h|h
    · exact Or.inr (hsub ⟨A,ha⟩ ⟨B,hb⟩ h)
    · exact Or.inl (hsub ⟨B,hb⟩ ⟨A,ha⟩ h)
  · have hin : Function.Injective g := by
      intro A B he
      exact Subtype.ext (Subset.antisymm (hsub B A he.ge) (hsub A B he.le))
    by_cases hne : Nonempty (rows E)
    · obtain ⟨A,_,hm⟩ := Finset.exists_max_image univ g univ_nonempty
      have hs : univ.image g ⊆ range (g A + 1) := by
        intro k hk
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (Nat.lt_succ_of_le (hm z hz))
      have hc := card_le_card hs
      rw [card_image_of_injective _ hin, card_univ, Fintype.card_coe, card_range] at hc
      exact lt_of_le_of_lt (Nat.mul_le_mul_left b (show (rows E).card - 1 ≤ g A by omega))
        (hf (p A))
    · have hz : (rows E).card = 0 := by
        rw [← Fintype.card_coe, Fintype.card_eq_zero_iff]
        exact not_nonempty_iff.mp hne
      simp [hz]
      omega


theorem levels_of_nested (h : Nested E) (hb : b*((rows E).card - 1) < q) :
    Levels b q (Mask E) := by
  classical
  let S (e : E) := (rows E).filter fun A => rowSet E e ⊂ A
  refine ⟨fun e => (S e).card, ?_, ?_⟩
  · intro e
    have hs : S e ⊂ rows E := by
      refine ⟨filter_subset _ _,fun hc => ?_⟩
      exact (mem_filter.mp (hc (edge_row e))).2.2 (Subset.refl _)
    have hc := card_lt_card hs
    exact lt_of_le_of_lt (Nat.mul_le_mul_left b
      (show (S e).card ≤ (rows E).card - 1 by omega)) hb
  · intro e z hh
    have hn : ¬ rowSet E z ⊆ rowSet E e := fun hx =>
      hh ((mem_rowSet e _).mp (hx (row_self z)))
    have ht : rowSet E e ⊂ rowSet E z :=
      ⟨(h _ (edge_row e) _ (edge_row z)).resolve_right hn,hn⟩
    apply card_lt_card
    constructor
    · intro A hA
      obtain ⟨ha,ha'⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨ha,lt_trans ht ha'⟩
    · intro hc
      have hz : rowSet E z ∈ S e := mem_filter.mpr ⟨edge_row z,ht⟩
      exact (mem_filter.mp (hc hz)).2.2 (Subset.refl _)

/-- A crossed bank needs one product per supported query exactly when
the rows are nested and the budget is below the first saving threshold. -/
theorem first_saving (b : ℕ) (hq : 1 ≤ q) (E : Finset (I × J)) :
    (∃ v < E.card, Lookup b q E v) ↔ ¬ Nested E ∨ q ≤ b*((rows E).card - 1) := by
  rw [save_iff]
  have he : Levels b q (Mask E) ↔ Nested E ∧ b*((rows E).card - 1) < q :=
    ⟨nested_of_levels hq, fun h => levels_of_nested h.1 h.2⟩
  rw [he, not_and_or, not_lt]

theorem necessary_width {v : ℕ} (h : Lookup b q E v) (hE : Nested E)
    (hb : b*((rows E).card - 1) < q) : E.card ≤ v := by
  by_contra! hv
  exact (save_iff b q E).mp ⟨v,hv,h⟩ (levels_of_nested hE hb)

theorem submask {v : ℕ} {S : Finset (I × J)}
    (h : Lookup b q E v) (hs : S ⊆ E) : Lookup b q S v := by
  obtain ⟨C,D,hh⟩ := h
  exact ⟨C,D,fun i j => ⟨(hh i j).1, fun hi => (hh i j).2 (hs hi)⟩⟩

theorem rectangle {v : ℕ} {S : Finset (I × J)} (hq : 1 ≤ q)
    (h : Lookup b q E v) (hs : S ⊆ E) (hr : ∀ p z : S, Mask S p z) :
    S.card ≤ v := by
  by_contra! hv
  apply (save_iff b q S).mp ⟨v,hv,submask h hs⟩
  exact ⟨fun _ => 0,fun _ => by simp; omega,fun p z hh => (hh (hr p z)).elim⟩

end TensorCuts.Masked

end
