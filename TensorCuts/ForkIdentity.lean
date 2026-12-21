module

public import TensorCuts.CutFactors

/-!
# Apply a supplied integer crossing in a product of edge functions
-/

@[expose] public section

namespace TensorCuts.Recross

open Finset

abbrev Pair (p q : ℕ) := Fin p × Fin q
abbrev Kernel := Value → Value → ℤ
abbrev Legs (p : ℕ) := Fin p → Value → ℤ

variable {p q x y : ℕ}

def enc (u : Pair p q) : Value := (u.1.val,u.2.val)

def Sized (x : ℕ) (X : Kernel) : Prop :=
  ∃ l r : Legs x, ∀ a b, X a b = ∑ j, l j a * r j b

/-- This finite premise is exactly the required two-wire identity.
There is no premise about any larger network or retrieval tensor. -/
def IntegralCross (p q x y : ℕ) : Prop :=
  ∃ X Y : Kernel, Sized x X ∧ Sized y Y ∧
    ∀ a b : Pair p q, X (enc a) (enc b) +
      Y (enc (a.1,b.2)) (enc (b.1,a.2)) = if a = b then (1:ℤ) else 0

def exchange (p q : ℕ) : Pair p q × Pair p q ≃ Pair p q × Pair p q where
  toFun t := ((t.1.1,t.2.2),(t.2.1,t.1.2))
  invFun t := ((t.1.1,t.2.2),(t.2.1,t.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def combine (l r : Fin p → ℤ) (s t : Fin q → ℤ) (X : Kernel) (z : ℤ) :=
  ∑ a : Pair p q, ∑ b : Pair p q,
    l a.1 * (s a.2 * (r b.1 * (t b.2 * (X (enc a) (enc b) * z))))

theorem fork_expansion (l r : Fin p → ℤ) (s t : Fin q → ℤ) (X Y : Kernel) (z : ℤ)
    (h : ∀ a b : Pair p q, X (enc a) (enc b) +
      Y (enc (a.1,b.2)) (enc (b.1,a.2)) = if a = b then (1:ℤ) else 0) :
    (∑ i, l i * r i) * ((∑ j, s j * t j) * z) =
    combine l r s t X z + combine l r t s Y z := by
  have h₂ : combine l r t s Y z =
      ∑ a : Pair p q, ∑ b : Pair p q, l a.1 * (s a.2 * (r b.1 * (t b.2 *
        (Y (enc (a.1,b.2)) (enc (b.1,a.2)) * z)))) := by
    let A (u : Pair p q × Pair p q) := l u.1.1 * (t u.1.2 * (r u.2.1 * (s u.2.2 *
      (Y (enc u.1) (enc u.2) * z))))
    let B (u : Pair p q × Pair p q) := l u.1.1 * (s u.1.2 * (r u.2.1 * (t u.2.2 *
      (Y (enc (u.1.1,u.2.2)) (enc (u.2.1,u.1.2)) * z))))
    have he : ∑ u, A u = ∑ u, B u :=
      Fintype.sum_equiv (exchange p q) A B (by intro u; dsimp [A,B,exchange]; ring)
    rw [Fintype.sum_prod_type A,Fintype.sum_prod_type B] at he
    exact he
  rw [h₂,combine,← sum_add_distrib]
  have h₃ (a : Pair p q) :
      (∑ b : Pair p q, l a.1 * (s a.2 * (r b.1 * (t b.2 * (X (enc a) (enc b) * z))))) +
      (∑ b : Pair p q, l a.1 * (s a.2 * (r b.1 * (t b.2 *
        (Y (enc (a.1,b.2)) (enc (b.1,a.2)) * z))))) =
        l a.1 * r a.1 * (s a.2 * t a.2) * z := by
    rw [← sum_add_distrib]
    simp only [← mul_add,← add_mul,h,ite_mul,mul_ite,zero_mul,mul_zero,one_mul]
    rw [Fintype.sum_ite_eq]
    ring
  simp only [h₃]
  rw [Fintype.sum_prod_type,← mul_assoc, sum_mul_sum]
  simp only [sum_mul]

def outer (l : Legs p) (a b : ℕ) (π : Value → ℕ) : Score :=
  fun z => ∑ i, l i (z a) * (if π (z b) = i.val then 1 else 0)

theorem outer_form (a b w : ℕ) (l : Legs (x^w)) (π : Value → ℕ) :
    EdgeForm x ⟨a,b,w⟩ (outer l a b π) :=
  ⟨l,fun i v => if π v = i.val then 1 else 0,fun _ => rfl⟩

theorem eval_outer (a b : ℕ) (l : Legs p) (π : Value → ℕ)
    (z : Assignment) (i : Fin p) (hi : π (z b) = i.val) :
    outer l a b π z = l i (z a) := by
  simp [outer,hi,Fin.val_eq_val]

end TensorCuts.Recross
