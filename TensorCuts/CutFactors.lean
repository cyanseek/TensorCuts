module

public import TensorCuts.Recross

/-!
# Integer networks on the two sides of a cut

An edge function has a concrete factorization. Its hidden index is
charged exactly once when the colors of the endpoints differ.
Summing at a vertex, even a vertex added by a crossing, preserves the
number of channels on every cut.
-/

@[expose] public section

namespace TensorCuts.Recross

open Finset

abbrev Value := ℕ × ℕ
abbrev Assignment := ℕ → Value
abbrev Score := Assignment → ℤ

def LocalTo (m : ℕ) (b : Bool) (f : Score) : Prop :=
  ∀ z z' : Assignment, (∀ i, m.testBit i = b → z i = z' i) → f z = f z'

def Separated (m w : ℕ) (f : Score) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (l r : J → Score),
    Fintype.card J = w ∧ (∀ j, LocalTo m false (l j)) ∧
    (∀ j, LocalTo m true (r j)) ∧ ∀ z, f z = ∑ j, l j z * r j z

variable {m w v K : ℕ} {f g : Score}

theorem local_unit {b : Bool} (hf : LocalTo m b f) : Separated m 1 f := by
  cases b
  · exact ⟨Unit,inferInstance,fun _ => f,fun _ _ => 1, by simp,
      fun _ => hf, fun _ _ _ _ => rfl, fun z => by simp⟩
  · exact ⟨Unit,inferInstance,fun _ _ => 1,fun _ => f, by simp,
      (fun _ _ _ _ => rfl), fun _ => hf, fun z => by simp⟩

theorem separated_mul (hf : Separated m w f) (hg : Separated m v g) :
    Separated m (w*v) (f*g) := by
  obtain ⟨J,ij,l,r,hj,hl,hr,hs⟩ := hf
  obtain ⟨I,ii,p,q,hi,hp,hq,ht⟩ := hg
  refine ⟨J × I,inferInstance,(fun t z => l t.1 z * p t.2 z),
    (fun t z => r t.1 z * q t.2 z),by simp [hj,hi],?_,?_,?_⟩
  · intro t z z' hz
    dsimp only
    rw [hl _ z z' hz,hp _ z z' hz]
  · intro t z z' hz
    dsimp only
    rw [hr _ z z' hz,hq _ z z' hz]
  · intro z
    rw [Pi.mul_apply,hs,ht,sum_mul_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    ring

def put (z : Assignment) (n : ℕ) (x : Value) : Assignment :=
  fun t => if t = n then x else z t

def contract {J : Type} [Fintype J] (n : ℕ) (u : J → Value) (f : Score) : Score :=
  fun z => ∑ j, f (put z n (u j))

theorem contract_local {J : Type} [Fintype J] (n : ℕ) (u : J → Value)
    {b : Bool} (hf : LocalTo m b f) : LocalTo m b (contract n u f) := by
  intro z z' h
  apply sum_congr rfl
  intro j _
  apply hf
  intro t ht
  simp [put,h t ht]

theorem opposite_fixed {b : Bool} {n : ℕ} (hf : LocalTo m b f) (h : m.testBit n ≠ b)
    (z : Assignment) (x : Value) : f (put z n x) = f z := by
  apply hf
  intro t ht
  have htn : t ≠ n := by rintro rfl; exact h ht
  simp [put,htn]

theorem separated_contract {J : Type} [Fintype J] (n : ℕ) (u : J → Value)
    (hf : Separated m w f) : Separated m w (contract n u f) := by
  obtain ⟨I,ii,l,r,hi,hl,hr,hs⟩ := hf
  cases h : m.testBit n with
  | false =>
    refine ⟨I,ii,fun i => contract n u (l i),r,hi,
      fun i => contract_local _ _ (hl i),hr,?_⟩
    intro z
    simp only [contract,hs,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (_ * ·) (opposite_fixed (hr i) (by simp [h]) z (u j))
  | true =>
    refine ⟨I,ii,l,fun i => contract n u (r i),hi,hl,
      fun i => contract_local _ _ (hr i),?_⟩
    intro z
    simp only [contract,hs,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (· * _) (opposite_fixed (hl i) (by simp [h]) z (u j))

def EdgeForm (K : ℕ) (e : Wire) (f : Score) : Prop :=
  ∃ l r : Fin (K^e.w) → Value → ℤ, ∀ z, f z = ∑ j, l j (z e.a) * r j (z e.b)

inductive Network (K : ℕ) : List Wire → Score → Prop
| nil : Network K [] 1
| cons {e l f g} (h : EdgeForm K e f) (t : Network K l g) : Network K (e::l) (f*g)

def charge (m : ℕ) (e : Wire) :=
  if m.testBit e.a == m.testBit e.b then 0 else e.w

theorem edge_cut {e : Wire} (h : EdgeForm K e f) (m : ℕ) :
    Separated m (K^charge m e) f := by
  obtain ⟨l,r,hs⟩ := h
  by_cases he : m.testBit e.a = m.testBit e.b
  · rw [charge,ite_eq_left (by simp [he]),pow_zero]
    apply local_unit (b := m.testBit e.a)
    intro z z' h
    rw [hs,hs,h e.a rfl,h e.b he.symm]
  · rw [charge,ite_eq_right (by simpa using he)]
    cases ha : m.testBit e.a with
    | false =>
      have hb : m.testBit e.b = true := by cases hb : m.testBit e.b <;> simp_all
      exact ⟨Fin (K^e.w),inferInstance,fun i z => l i (z e.a),fun i z => r i (z e.b),
        Fintype.card_fin _,fun i _ _ hz => congrArg (l i) (hz e.a ha),
        fun i _ _ hz => congrArg (r i) (hz e.b hb),hs⟩
    | true =>
      have hb : m.testBit e.b = false := by cases hb : m.testBit e.b <;> simp_all
      refine ⟨Fin (K^e.w),inferInstance,fun i z => r i (z e.b),fun i z => l i (z e.a),
        Fintype.card_fin _,fun i _ _ hz => congrArg (r i) (hz e.b hb),
        fun i _ _ hz => congrArg (l i) (hz e.a ha),?_⟩
      intro z
      rw [hs]
      exact sum_congr rfl fun _ _ => mul_comm _ _

theorem network_cut {l : List Wire} (h : Network K l f) (m : ℕ) :
    Separated m (K^(l.map (charge m)).sum) f := by
  induction h with
  | nil =>
    simp only [List.map_nil,List.sum_nil,pow_zero]
    exact local_unit (b := false) (fun _ _ _ => rfl)
  | cons h _ ih =>
    rw [List.map_cons,List.sum_cons,pow_add]
    exact separated_mul (edge_cut h m) ih

theorem network_perm {l l' : List Wire} (h : l.Perm l') :
    Network K l f → Network K l' f := by
  induction h generalizing f with
  | nil => exact id
  | cons _ _ ih =>
    intro hk
    cases hk with
    | cons a b => exact .cons a (ih b)
  | swap =>
    intro hk
    cases hk with
    | cons a b =>
      cases b with
      | cons d c =>
        rw [mul_left_comm]
        exact .cons d (.cons a c)
  | trans _ _ ih jh => exact fun h => jh (ih h)

end TensorCuts.Recross
