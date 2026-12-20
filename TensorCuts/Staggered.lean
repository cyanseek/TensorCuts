module

public import TensorCuts.Lanes

/-!
# Packing the old and extra paths simultaneously

In larger blocks the old paths leave all unit steps and all transitions
decreasing the residue by just one available. Every extra path uses
these edges and the horizontal transitions out of smaller blocks.
-/

@[expose] public section

namespace TensorCuts.Masked.Balanced

open Finset

variable {r M u b q : ℕ}

def old (u : ℕ) (g : pairs M) (t : Fin (2*r+1)) : Vertex × Vertex :=
  let x := g.val.1.val
  let y := g.val.2.val
  let j := t.val/2
  let w := if r+1-u ≤ j ∧ y = x+1 then M else y
  if t.val % 2 = 0 then ((j,x),(j,w))
  else ((j,w),(j+1,x))

theorem old_mem (u : ℕ) (g : pairs M) (t : Fin (2*r+1)) :
    old u g t ∈ extra r M u := by
  have hg := pair_lt g
  simp only [old,extra_mem,vertex_mem]
  split_ifs <;> simp <;> omega

theorem old_inj (u : ℕ) (g h : pairs M) (t v : Fin (2*r+1))
    (he : old u g t = old u h v) : g = h ∧ t = v := by
  simp only [old] at he
  rw [Subtype.ext_iff,Prod.ext_iff]
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega

theorem old_join (u : ℕ) (g : pairs M) (t : Fin (2*r)) :
    (old u g t.succ).1 = (old u g t.castSucc).2 := by
  simp only [old,Fin.val_succ,Fin.val_castSucc]
  split_ifs <;> simp <;> omega

theorem disjoint_routes (hu : u ≤ r) (g : pairs M) (k : Lane r M u)
    (t v : Fin (2*r+1)) : old u g t ≠ fresh k v := by
  intro he
  have hh := slot_type (z := base k) (t := v.val) (shape hu k).2.2
  unfold fresh at he
  dsimp only at hh
  rw [← he] at hh
  have hg := pair_lt g
  simp only [old] at hh
  split_ifs at hh <;> simp at hh <;> omega

abbrev Paths (r M u : ℕ) := pairs M ⊕ Lane r M u

def route (hu : u ≤ r) (e : Paths r M u × Fin (2*r+1)) : extra r M u :=
  Sum.elim (fun g => (⟨old u g e.2,old_mem _ _ _⟩ : extra r M u))
    (fun k => (⟨fresh k e.2,slot_mem hu e.2.isLt (shape hu k)⟩ : extra r M u)) e.1

theorem route_inj (M : ℕ) (hu : u ≤ r) :
    Function.Injective (route (M := M) hu) := by
  rintro ⟨g,t⟩ ⟨k,v⟩ he
  cases g with
  | inl g =>
    cases k with
    | inl h =>
      obtain ⟨rfl,rfl⟩ := old_inj u g h t v (congrArg Subtype.val he)
      rfl
    | inr k => exact (disjoint_routes hu g k t v (congrArg Subtype.val he)).elim
  | inr g =>
    cases k with
    | inl h => exact (disjoint_routes hu h g v t (congrArg Subtype.val he.symm)).elim
    | inr k =>
      obtain ⟨rfl,rfl⟩ := fresh_inj hu g k t v (congrArg Subtype.val he)
      rfl

theorem route_join (hu : u ≤ r) (g : Paths r M u) (t : Fin (2*r)) :
    (route hu (g,t.succ)).val.1 = (route hu (g,t.castSucc)).val.2 := by
  cases g with
  | inl g => exact old_join u g t
  | inr k => exact slot_join (z := base k) (t := t.val) (shape hu k).2.2

theorem route_hole (hu : u ≤ r) (g : Paths r M u) (t : Fin (2*r)) :
    ¬ Mask (extra r M u) (route hu (g,t.succ)) (route hu (g,t.castSucc)) := by
  unfold Mask Visible
  rw [route_join]
  simp [extra_mem]

theorem upper (M : ℕ) (hu : u ≤ r) (hq : q ≤ b*(2*r)) :
    ∃ v, Lookup b q (extra r M u) v ∧ v + (pairs M).card +
      M/(r+1)*u + (M%(r+1)+u-(r+1)) ≤ (extra r M u).card := by
  obtain ⟨v,hv,hr⟩ := pack _ (route_inj M hu) (route_hole hu) hq
  have he : Fintype.card (Paths r M u) =
      (pairs M).card + (M/(r+1)*u + (M%(r+1)+u-(r+1))) := by
    rw [Fintype.card_sum,Fintype.card_coe,lane_card]
  exact ⟨v,hv,by omega⟩


theorem remainder_gap {s h u : ℕ} (hh : h < s) (hu : u < s) :
    u*h/s ≤ (h+u-s) + s/4 := by
  have hq : 4*(u*h) ≤ (4*(h+u-s)+s)*s := by
    by_cases hs : h + u ≤ s
    · rw [Nat.sub_eq_zero_of_le hs]
      have hp := Nat.mul_self_le_mul_self hs
      zify at hp ⊢
      nlinarith only [hp, sq_nonneg ((u:ℤ)-h)]
    · have hle : s ≤ h + u := by omega
      have h1 := Nat.mul_le_mul_left (h+u-s) (show h+u-s ≤ s by omega)
      have h3 := Nat.sub_add_cancel hle
      zify at h1 h3 ⊢
      nlinarith only [h1,sq_nonneg ((u:ℤ)-h),
        congrArg (fun x : ℤ => x^2) h3, congrArg (fun x : ℤ => x*s) h3]
  have hl : 4*(u*h/s)*s ≤ (4*(h+u-s)+s)*s := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 4 (Nat.div_mul_le_self (u*h) s)).trans hq
  have := Nat.le_of_mul_le_mul_right hl (show 0 < s by omega)
  omega

theorem mixed_div (M u : ℕ) {s : ℕ} (hs : 0 < s) :
    u*M/s = M/s*u + u*(M%s)/s := by
  have he : u*M = s*(M/s*u) + u*(M%s) := by
    calc
      _ = u*(s*(M/s)+M%s) := by rw [Nat.div_add_mod]
      _ = _ := by ring
  rw [he,Nat.mul_add_div hs]

/-- Length-independent additive optimality guarantee. -/
theorem uniform_gap (M : ℕ) (hu : u ≤ r) (hb : 0 < b) (hq : q = b*(2*r)) :
    ∃ v, Lookup b q (extra r M u) v ∧
      ∀ w, Lookup b q (extra r M u) w → v ≤ w + (r+1)/4 := by
  obtain ⟨v,hv,hr⟩ := upper M hu hq.le
  refine ⟨v,hv,?_⟩
  intro w hw
  have hl := lower hu hb hq hw
  rw [mixed_div _ _ (by omega)] at hl
  have hm := remainder_gap (Nat.mod_lt M (show 0 < r+1 by omega)) (Nat.lt_succ_of_le hu)
  omega

/-- The rounded formula is exact whenever the scalar gap vanishes. -/
theorem sharp (M : ℕ) (hu : u ≤ r) (hb : 0 < b) (hq : q = b*(2*r))
    (he : u*(M%(r+1))/(r+1) = M%(r+1)+u-(r+1)) :
    let width := ((r+1)*M+u).choose 2 - M.choose 2 - u*M/(r+1)
    Lookup b q (extra r M u) width ∧
      ∀ v, Lookup b q (extra r M u) v → width ≤ v := by
  dsimp only
  obtain ⟨v,hv,hv'⟩ := upper M hu hq.le
  have hl (v) (h : Lookup b q (extra r M u) v) :
      ((r+1)*M+u).choose 2 - M.choose 2 - u*M/(r+1) ≤ v := by
    have hw := lower hu hb hq h
    rw [extra_card _ hu,pairs_card] at hw
    omega
  refine ⟨?_,hl⟩
  have him := hl v hv
  rw [extra_card _ hu,pairs_card] at hv'
  have hdiv := mixed_div M u (show 0 < r+1 by omega)
  rwa [show ((r+1)*M+u).choose 2 - M.choose 2 - u*M/(r+1) = v by omega]

theorem four_bits (M : ℕ) (hu : u < 3) (hb : 0 < b) :
    let width := (3*M+u).choose 2 - M.choose 2 - u*M/3
    Lookup b (4*b) (extra 2 M u) width ∧
      ∀ v, Lookup b (4*b) (extra 2 M u) v → width ≤ v := by
  apply sharp M (show u ≤ 2 by omega) hb (show 4*b = b*(2*2) by ring)
  interval_cases u <;> omega

end TensorCuts.Masked.Balanced

end
