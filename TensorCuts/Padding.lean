module

public import TensorCuts.Extra

/-!
# Rerouting the final edges to attain the rounded bound

Every full group of r+1 residues in the last block supplies one more
path. Reroute its r consecutive edges to the added vertex, then link
the freed edges to the constant-residue transitions.
-/

@[expose] public section

namespace TensorCuts.Masked

open Finset
open scoped Classical

variable {r M b q : ℕ}

abbrev GroupIndex (r M : ℕ) := Fin (M/(r+1))

def first (k : GroupIndex r M) : ℕ := k.val*(r+1)

theorem first_bound (k : GroupIndex r M) : first k + r < M := by
  have hm := (Nat.le_div_iff_mul_le (by omega : 0 < r+1)).mp
    (show k.val + 1 ≤ M/(r+1) from k.isLt)
  rw [Nat.add_mul,one_mul] at hm
  unfold first
  omega

theorem first_gap {i j : GroupIndex r M} (h : i < j) : first i + r < first j := by
  have he := Nat.mul_le_mul_right (r+1) (show i.val+1 ≤ j.val from h)
  rw [Nat.add_mul,one_mul] at he
  unfold first
  omega

theorem first_unique {i j : GroupIndex r M} (h : first i = first j) : i = j := by
  rcases lt_trichotomy i j with he|he|he
  · have := first_gap he
    omega
  · exact he
  · have := first_gap he
    omega

def freed (r M x : ℕ) : Prop :=
  ∃ k : GroupIndex r M, first k ≤ x ∧ x < first k + r

theorem last_fixed (k : GroupIndex r M) : ¬ freed r M (first k + r) := by
  rintro ⟨j,h1,h2⟩
  rcases lt_trichotomy j k with he|he|he
  · have := first_gap he
    omega
  · subst j
    omega
  · have := first_gap he
    omega

noncomputable def reroute (g : pairs M) (t : Fin (2*r+1)) : Vertex × Vertex :=
  let x := g.val.1.val
  let y := g.val.2.val
  let j := t.val/2
  if t.val % 2 = 0 then
    ((j,x),(j,if t.val = 2*r ∧ y=x+1 ∧ freed r M x then M else y))
  else ((j,y),(j+1,x))

def bonus (k : GroupIndex r M) (t : Fin (2*r+1)) : Vertex × Vertex :=
  let a := first k
  let x := a + (t.val-r)
  if t.val < r then ((t.val,a),(t.val+1,a))
  else if t.val < 2*r then ((r,x),(r,x+1))
  else ((r,x),(r,M))

theorem reroute_mem (g : pairs M) (t : Fin (2*r+1)) :
    reroute g t ∈ extra r M := by
  have hg := pair_lt g
  simp only [reroute,extra_mem,vertex_mem]
  split_ifs <;> simp <;> omega

theorem bonus_mem (k : GroupIndex r M) (t : Fin (2*r+1)) :
    bonus k t ∈ extra r M := by
  have hk := first_bound k
  simp only [bonus,extra_mem,vertex_mem]
  split_ifs <;> simp <;> omega

theorem reroute_inj (g h : pairs M) (t u : Fin (2*r+1))
    (he : reroute g t = reroute h u) : g = h ∧ t = u := by
  simp only [reroute] at he
  rw [Subtype.ext_iff,Prod.ext_iff]
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega

theorem bonus_inj (k j : GroupIndex r M) (t u : Fin (2*r+1))
    (he : bonus k t = bonus j u) : k = j ∧ t = u := by
  have hk := first_bound k
  have hj := first_bound j
  have hs : first k + r < first j ∨ k = j ∨ first j + r < first k := by
    rcases lt_trichotomy k j with h|h|h
    · exact Or.inl (first_gap h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (first_gap h))
  simp only [bonus] at he
  have h0 : first k = first j := by
    by_contra h0
    have hn : k ≠ j := fun h => h0 (congrArg first h)
    have hd := hs.imp_right (fun hh => hh.resolve_left hn)
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
  have heq := first_unique h0
  subst j
  refine ⟨rfl,?_⟩
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega


theorem separate (g : pairs M) (k : GroupIndex r M) (t u : Fin (2*r+1)) :
    reroute g t ≠ bonus k u := by
  have hg := pair_lt g
  have hk := first_bound k
  have hf : ∀ x, first k ≤ x → x < first k + r → freed r M x :=
    fun _ ha hb => ⟨k,ha,hb⟩
  have hlast := last_fixed k
  intro he
  by_cases hu : u.val < r
  · simp only [bonus,ite_eq_left hu,reroute] at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
  by_cases hu' : u.val < 2*r
  · have hfree : freed r M g.val.1.val := by
      apply hf
      · simp only [bonus,ite_eq_right hu,ite_eq_left hu',reroute] at he
        split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
      · simp only [bonus,ite_eq_right hu,ite_eq_left hu',reroute] at he
        split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
    simp only [bonus,ite_eq_right hu,ite_eq_left hu',reroute,hfree,and_true] at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
  · have hfix : g.val.1.val = first k + r := by
      simp only [bonus,ite_eq_right hu,ite_eq_right hu',reroute] at he
      split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
    have hno : ¬ freed r M g.val.1.val := hfix.symm ▸ hlast
    simp only [bonus,ite_eq_right hu,ite_eq_right hu',reroute,hno,and_false,
      ite_false] at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega


def Route (r M : ℕ) := pairs M ⊕ GroupIndex r M

noncomputable instance (r M : ℕ) : Fintype (Route r M) := by
  unfold Route
  infer_instance

noncomputable def stepEdge (r M : ℕ) (e : Route r M × Fin (2*r+1)) : extra r M :=
  Sum.elim (fun g => (⟨reroute g e.2,reroute_mem _ _⟩ : extra r M))
    (fun k => (⟨bonus k e.2,bonus_mem _ _⟩ : extra r M)) e.1

theorem step_inj (r M : ℕ) : Function.Injective (stepEdge r M) := by
  rintro ⟨g,t⟩ ⟨k,u⟩ he
  change pairs M ⊕ GroupIndex r M at g k
  cases g with
  | inl g =>
    cases k with
    | inl h =>
      obtain ⟨rfl,rfl⟩ := reroute_inj g h t u (congrArg Subtype.val he)
      rfl
    | inr k => exact (separate g k t u (congrArg Subtype.val he)).elim
  | inr g =>
    cases k with
    | inl h => exact (separate h g u t (congrArg Subtype.val he.symm)).elim
    | inr k =>
      obtain ⟨rfl,rfl⟩ := bonus_inj g k t u (congrArg Subtype.val he)
      rfl

theorem step_continuous (g : Route r M) (t : Fin (2*r)) :
    (stepEdge r M (g,t.succ)).val.1 = (stepEdge r M (g,t.castSucc)).val.2 := by
  change pairs M ⊕ GroupIndex r M at g
  cases g with
  | inl g =>
    change (reroute g t.succ).1 = (reroute g t.castSucc).2
    simp only [reroute,Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> simp <;> omega
  | inr k =>
    change (bonus k t.succ).1 = (bonus k t.castSucc).2
    simp only [bonus,Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> simp <;> omega

theorem step_hole (g : Route r M) (t : Fin (2*r)) :
    ¬ Mask (extra r M) (stepEdge r M (g,t.succ)) (stepEdge r M (g,t.castSucc)) := by
  unfold Mask Visible
  rw [step_continuous]
  simp [extra_mem]

theorem extra_upper (r M : ℕ) (hq : q ≤ b*(2*r)) :
    ∃ v, Lookup b q (extra r M) v ∧
      v + (pairs M).card + M/(r+1) ≤ (extra r M).card := by
  obtain ⟨v,hv,hr⟩ := pack (stepEdge r M) (step_inj r M) step_hole hq
  have he : Fintype.card (Route r M) = (pairs M).card + M/(r+1) := by
    unfold Route
    simp [GroupIndex]
  exact ⟨v,hv,by omega⟩

theorem extra_formula (r M : ℕ) (hb : 0 < b) (hq : q = b*(2*r)) :
    Lookup b q (extra r M) (((r+1)*M+1).choose 2 - M.choose 2 - M/(r+1)) ∧
    ∀ v, Lookup b q (extra r M) v → ((r+1)*M+1).choose 2 - M.choose 2 - M/(r+1) ≤ v := by
  have hh (v) (h : Lookup b q (extra r M) v) := extra_lower hb hq h
  obtain ⟨v,hv,hl⟩ := extra_upper r M hq.le
  have hu := hh v hv
  rw [extra_card,pairs_card] at hl hu
  constructor
  · rwa [show ((r+1)*M+1).choose 2 - M.choose 2 - M/(r+1) = v by omega]
  · intro u h
    have hc := hh u h
    rw [extra_card,pairs_card] at hc
    omega

end TensorCuts.Masked

end
