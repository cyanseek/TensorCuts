module

public import TensorCuts.Transport

/-!
# Balancing four letters with two fixed outputs

The input alphabet in order is H, A, L, b. H and A are flexible,
L forces zero and b forces one. The peak is measured in units of
the mass of the all-H word.
-/

@[expose] public section

namespace TensorCuts.Shortcut

open Finset

abbrev X (n : ℕ) := Fin n → Fin 4
abbrev Y (n : ℕ) := Fin n → Bool
abbrev Rule (n : ℕ) := X n → Y n

variable {n r s : ℕ} {q : ℝ}

def H (n : ℕ) : X n := fun _ => 0
def b (n : ℕ) : X n := fun _ => 3
def O (n : ℕ) : Y n := fun _ => false
def I (n : ℕ) : Y n := fun _ => true

def Eligible (x : X n) (y : Y n) := ∀ t,
  (x t = 2 → y t = false) ∧ (x t = 3 → y t = true)

noncomputable def value (q : ℝ) (a : Fin 4) : ℝ :=
  if a = 0 then 1 else if a = 3 then q else (1-3*q)/2

noncomputable def mass (q : ℝ) (x : X n) : ℝ := ∏ t, value q (x t)

noncomputable def fiber {α β : Type} [Fintype α] [DecidableEq β]
    (w : α → ℝ) (f : α → β) (y : β) : ℝ :=
  ∑ x, if f x = y then w x else 0

noncomputable def load (q : ℝ) (f : Rule n) (y : Y n) := fiber (mass q) f y

theorem Hb_ne (hn : 0 < n) : H n ≠ b n := fun e => by
  have := congrFun e ⟨0, hn⟩
  simp [H, b] at this

theorem OI_ne (hn : 0 < n) : O n ≠ I n := fun e => by
  have := congrFun e ⟨0, hn⟩
  simp [O, I] at this

@[simp] theorem mass_H (q : ℝ) (n : ℕ) : mass q (H n) = 1 := by
  simp [mass, H, value]

@[simp] theorem mass_b (q : ℝ) (n : ℕ) : mass q (b n) = q^n := by
  simp [mass, b, value]

theorem mass_min (h0 : 0 < q) (h1 : 11*q ≤ 1) (x : X n) : q^n ≤ mass q x := by
  calc
    _ = ∏ _t : Fin n, q := by simp
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => h0.le)
      intro t _
      unfold value
      split_ifs <;> linarith

theorem load_nonneg (h0 : 0 < q) (h1 : 11*q ≤ 1) (f : Rule n) (y : Y n) :
    0 ≤ load q f y := by
  apply sum_nonneg
  intro x _
  split
  · exact (pow_nonneg h0.le n).trans (mass_min h0 h1 x)
  · exact le_rfl

/-- The all-H word and the rigid preimage of its output always collide. -/
theorem forced_pair (hn : 0 < n) (h0 : 0 < q) (h1 : 11*q ≤ 1)
    (f : Rule n) (legal : ∀ x, Eligible x (f x)) :
    1 + q^n ≤ load q f (f (H n)) := by
  let y := f (H n)
  let x : X n := fun t => if y t then 3 else 2
  have hxy : f x = y := by
    funext t
    cases e : y t with
    | true => exact (legal x t).2 (by simp [x, e])
    | false => exact (legal x t).1 (by simp [x, e])
  have ne : H n ≠ x := by
    intro e
    have := congrFun e ⟨0, hn⟩
    cases h : y ⟨0, hn⟩ <;> simp [H, x, h] at this
  calc
    _ ≤ 1 + mass q x := by gcongr; exact mass_min h0 h1 x
    _ = ∑ z ∈ ({H n, x} : Finset (X n)), if f z = y then mass q z else 0 := by
      rw [sum_pair ne]
      simp [hxy, y]
    _ ≤ _ := by
      apply sum_le_univ_sum_of_nonneg
      intro z
      split
      · exact (pow_nonneg h0.le n).trans (mass_min h0 h1 z)
      · exact le_rfl

structure Balanced (q : ℝ) (f : Rule n) : Prop where
  legal : ∀ x, Eligible x (f x)
  high : f (H n) = I n
  low : f (b n) = I n
  zeros : load q f (O n) = (1-3*q)^n
  ones : load q f (I n) = 1+q^n
  mixed : ∀ y, y ≠ O n → y ≠ I n → load q f y ≤ 1-q^(n-1)

def first : Rule 1 := fun x _ => decide (x 0 = 0 ∨ x 0 = 3)

theorem first_balanced (q : ℝ) : Balanced q first := by
  have h (y : Y 1) : y = O 1 ∨ y = I 1 := by
    cases e : y 0
    · exact Or.inl (funext fun i => by fin_cases i; exact e)
    · exact Or.inr (funext fun i => by fin_cases i; exact e)
  let e : Fin 4 ≃ X 1 := ⟨fun a _ => a, fun x => x 0, fun _ => rfl,
    fun x => funext fun t => by fin_cases t; rfl⟩
  refine ⟨?_, rfl, rfl, ?_, ?_, fun y ho hi => (h y).elim (fun t => (ho t).elim)
    (fun t => (hi t).elim)⟩
  · intro x t
    fin_cases t
    constructor <;> intro hx <;> simp [first, show x 0 = _ from hx]
  all_goals
    unfold load fiber
    rw [← e.sum_comp, Fin.sum_univ_four]
    simp [e, mass, first, value, O, I, funext_iff]

/-- Re-route just one input. This equality also covers a change to the
same output. -/
theorem fiber_update {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (w : α → ℝ) (f : α → β) (a : α) (v y : β) :
    fiber w (Function.update f a v) y =
      fiber w f y - (if f a = y then w a else 0) + (if v = y then w a else 0) := by
  let t := fun x => (if v = y then w x else 0) - (if f x = y then w x else 0)
  have h (x : α) :
      (if Function.update f a v x = y then w x else 0) =
      (if f x = y then w x else 0) + (if x = a then t x else 0) := by
    by_cases hx : x = a
    · subst x; simp [t]
    · simp [hx]
  unfold fiber
  simp_rw [h, sum_add_distrib, Fintype.sum_ite_eq']
  unfold t
  ring

theorem ap_eq {α : Type} {x x' : Fin r → α} {y y' : Fin s → α} :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  change Fin.appendEquiv r s (x,y) = Fin.appendEquiv r s (x',y') ↔ _
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

theorem ap_const (r s : ℕ) {α : Type} (a : α) :
    Fin.append (fun _ : Fin r => a) (fun _ : Fin s => a) = fun _ => a := by
  funext t
  refine Fin.addCases ?_ ?_ t
  · intro i; rw [Fin.append_left]
  · intro i; rw [Fin.append_right]

theorem ap_eligible {x : X r} {x' : X s} {y : Y r} {y' : Y s}
    (hx : Eligible x y) (hx' : Eligible x' y') :
    Eligible (Fin.append x x') (Fin.append y y') := by
  intro t
  refine Fin.addCases ?_ ?_ t
  · intro i; simp only [Fin.append_left]; exact hx i
  · intro i; simp only [Fin.append_right]; exact hx' i

@[simp] theorem ap_mass (q : ℝ) (x : X r) (x' : X s) :
    mass q (Fin.append x x') = mass q x * mass q x' := by
  unfold mass
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

def together (f : Rule r) (g : Rule s) : Rule (r+s) :=
  fun x => Fin.append (f ((Fin.appendEquiv r s).symm x).1) (g ((Fin.appendEquiv r s).symm x).2)

@[simp] theorem together_ap (f : Rule r) (g : Rule s) (x : X r) (x' : X s) :
    together f g (Fin.append x x') = Fin.append (f x) (g x') := by
  change together f g (Fin.appendEquiv r s (x,x')) = _
  simp [together]

theorem together_load (q : ℝ) (f : Rule r) (g : Rule s) (y : Y r) (y' : Y s) :
    load q (together f g) (Fin.append y y') = load q f y * load q g y' := by
  unfold load fiber
  rw [← (Fin.appendEquiv r s).sum_comp, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro x' _
  change (if together f g (Fin.append x x') = Fin.append y y' then
    mass q (Fin.append x x') else 0) = _
  by_cases h : f x = y <;> by_cases h' : g x' = y' <;> simp [ap_eq, h, h']

/-- Divert the two mixed all-H/all-b concatenations. -/
def combine (f : Rule r) (g : Rule s) : Rule (r+s) :=
  Function.update
    (Function.update (together f g) (Fin.append (H r) (b s)) (Fin.append (O r) (I s)))
    (Fin.append (b r) (H s)) (Fin.append (I r) (O s))

variable {f : Rule r} {g : Rule s}

theorem combine_legal (A : Balanced q f) (B : Balanced q g) (x : X (r+s)) :
    Eligible x (combine f g x) := by
  unfold combine
  by_cases h : x = Fin.append (b r) (H s)
  · rw [h, Function.update_self]
    apply ap_eligible <;> simp [Eligible, b, H, I]
  rw [Function.update_of_ne h]
  by_cases h' : x = Fin.append (H r) (b s)
  · rw [h', Function.update_self]
    apply ap_eligible <;> simp [Eligible, b, H, I]
  rw [Function.update_of_ne h']
  obtain ⟨⟨u,v⟩, rfl⟩ := (Fin.appendEquiv r s).surjective x
  change Eligible (Fin.append u v) (together f g (Fin.append u v))
  rw [together_ap]
  exact ap_eligible (A.legal u) (B.legal v)

theorem combine_special (hr : 0 < r) (hs : 0 < s) (A : Balanced q f) (B : Balanced q g) :
    combine f g (H (r+s)) = I (r+s) ∧ combine f g (b (r+s)) = I (r+s) := by
  have hh : H (r+s) = Fin.append (H r) (H s) := (ap_const r s 0).symm
  have hb : b (r+s) = Fin.append (b r) (b s) := (ap_const r s 3).symm
  have hi : I (r+s) = Fin.append (I r) (I s) := (ap_const r s true).symm
  rw [hh, hb, hi]
  simp [combine, ap_eq, Hb_ne hr, Hb_ne hs, (Hb_ne hr).symm,
    (Hb_ne hs).symm, A.high, A.low, B.high, B.low]

theorem combine_load (hr : 0 < r) (A : Balanced q f) (B : Balanced q g) (y : Y r) (z : Y s) :
    load q (combine f g) (Fin.append y z) =
      load q f y * load q g z -
      (if I r = y ∧ I s = z then q^s else 0) +
      (if O r = y ∧ I s = z then q^s else 0) -
      (if I r = y ∧ I s = z then q^r else 0) +
      (if I r = y ∧ O s = z then q^r else 0) := by
  have hd : Fin.append (b r) (H s) ≠ Fin.append (H r) (b s) :=
    fun e => (Hb_ne hr) (ap_eq.mp e).1.symm
  have L := together_load q f g y z
  unfold load at *
  rw [combine, fiber_update, fiber_update, L, Function.update_of_ne hd]
  simp [A.high, A.low, B.high, B.low, ap_eq]

theorem zero_bound (hn : 0 < n) (h0 : 0 < q) (h1 : 11*q ≤ 1) :
    (1-3*q)^n ≤ 1-3*q := by
  have e := pow_le_pow_of_le_one (by linarith : 0 ≤ 1-3*q) (by linarith)
    (show 1 ≤ n from hn)
  simpa using e

theorem Balanced.bound (A : Balanced q f) (hr : 0 < r)
    (h0 : 0 < q) (h1 : 11*q ≤ 1) (y : Y r) : load q f y ≤ 1+q^r := by
  by_cases hy : y = O r
  · rw [hy, A.zeros]
    exact (zero_bound hr h0 h1).trans (by linarith [pow_nonneg h0.le r])
  by_cases hi : y = I r
  · exact (hi ▸ A.ones.le : load q f y ≤ 1+q^r)
  exact (A.mixed y hy hi).trans (by linarith [pow_nonneg h0.le r, pow_nonneg h0.le (r-1)])

theorem propagate (hr : 0 < r) (gap : r ≤ s+1)
    (h0 : 0 < q) (h1 : 11*q ≤ 1) :
    (1-q^(r-1))*(1+q^s) ≤ 1-q^(r+s-1) := by
  have h := pow_le_pow_of_le_one h0.le (by linarith : q ≤ 1)
    (show r-1 ≤ s by omega)
  rw [show r+s-1 = r-1+s by omega, pow_add]
  linarith

theorem divert (hr : 0 < r) (hs : 0 < s) (h0 : 0 < q) (h1 : 11*q ≤ 1) :
    (1-3*q)^r*(1+q^s)+q^s ≤ 1-q^(r+s-1) := by
  have hq : q ≤ 1 := by linarith
  have hp : q^s ≤ q := by
    simpa using pow_le_pow_of_le_one h0.le hq (show 1 ≤ s from hs)
  have ht : q^(r+s-1) ≤ q := by
    simpa using pow_le_pow_of_le_one h0.le hq (show 1 ≤ r+s-1 by omega)
  calc
    _ ≤ (1-3*q)*(1+q)+q := by
      apply add_le_add _ hp
      exact mul_le_mul (zero_bound hr h0 h1) (by linarith)
        (by positivity) (by linarith)
    _ ≤ _ := by nlinarith [sq_nonneg q]

theorem combine_balanced (hr : 0 < r) (hs : 0 < s)
    (rs : r ≤ s+1) (sr : s ≤ r+1) (h0 : 0 < q) (h1 : 11*q ≤ 1)
    (A : Balanced q f) (B : Balanced q g) : Balanced q (combine f g) := by
  have ho : O (r+s) = Fin.append (O r) (O s) := (ap_const r s false).symm
  have hi : I (r+s) = Fin.append (I r) (I s) := (ap_const r s true).symm
  obtain ⟨ah, ab⟩ := combine_special hr hs A B
  refine ⟨combine_legal A B, ah, ab, ?_, ?_, ?_⟩
  · rw [ho, combine_load hr A B, A.zeros, B.zeros, pow_add]
    simp [(OI_ne hr).symm, (OI_ne hs).symm]
  · rw [hi, combine_load hr A B, A.ones, B.ones, pow_add]
    simp [OI_ne hr, OI_ne hs]
    ring
  intro x no ni
  rw [ho] at no
  rw [hi] at ni
  obtain ⟨⟨y,z⟩, rfl⟩ := (Fin.appendEquiv r s).surjective x
  change load q (combine f g) (Fin.append y z) ≤ _
  rw [combine_load hr A B]
  by_cases yy : y = O r ∨ y = I r
  · by_cases zz : z = O s ∨ z = I s
    · rcases yy with rfl | rfl <;> rcases zz with rfl | rfl
      · exact (no rfl).elim
      · simpa [A.zeros, B.ones, (OI_ne hr).symm, OI_ne hs] using divert hr hs h0 h1
      · simpa [A.ones, B.zeros, OI_ne hr, (OI_ne hs).symm, mul_comm, add_comm] using
          divert hs hr h0 h1
      · exact (ni rfl).elim
    push Not at zz
    simp only [Ne.symm zz.1, Ne.symm zz.2, and_false, ↓reduceIte, sub_zero, add_zero]
    rw [mul_comm, Nat.add_comm r s]
    exact (mul_le_mul (B.mixed z zz.1 zz.2) (A.bound hr h0 h1 y)
      (load_nonneg h0 h1 f y) ((load_nonneg h0 h1 g z).trans (B.mixed z zz.1 zz.2))).trans
        (propagate hs sr h0 h1)
  push Not at yy
  simp only [Ne.symm yy.1, Ne.symm yy.2, false_and, ↓reduceIte, sub_zero, add_zero]
  exact (mul_le_mul (A.mixed y yy.1 yy.2) (B.bound hs h0 h1 z)
    (load_nonneg h0 h1 g z) ((load_nonneg h0 h1 f y).trans (A.mixed y yy.1 yy.2))).trans
      (propagate hr rs h0 h1)

/-- Balanced splitting constructs a legal rule at every positive length. -/
theorem exists_balanced (h0 : 0 < q) (h1 : 11*q ≤ 1) (n : ℕ) (hn : 0 < n) :
    ∃ f : Rule n, Balanced q f := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ht : n = 1
    · subst n; exact ⟨first, first_balanced q⟩
    obtain ⟨f, A⟩ := ih (n/2) (by omega) (by omega)
    obtain ⟨g, B⟩ := ih (n-n/2) (by omega) (by omega)
    have sol : ∃ z : Rule (n/2+(n-n/2)), Balanced q z :=
      ⟨combine f g, combine_balanced (by omega) (by omega) (by omega) (by omega) h0 h1 A B⟩
    rwa [show n/2+(n-n/2) = n by omega] at sol

/-- Exact peak for the binary-output subproblem, even against arbitrary
joint choices over positions. -/
theorem binary_optimum (hn : 0 < n) (h0 : 0 < q) (h1 : 11*q ≤ 1) :
    (∃ f : Rule n, (∀ x, Eligible x (f x)) ∧ ∀ y, load q f y ≤ 1+q^n) ∧
    ∀ g : Rule n, (∀ x, Eligible x (g x)) → ∃ y, 1+q^n ≤ load q g y := by
  obtain ⟨f, A⟩ := exists_balanced h0 h1 n hn
  exact ⟨⟨f, A.legal, A.bound hn h0 h1⟩, fun g legal => ⟨g (H n), forced_pair hn h0 h1 g legal⟩⟩

end TensorCuts.Shortcut

end
