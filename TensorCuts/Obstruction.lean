module

public import TensorCuts.Binary

/-!
# Which way can a critical action travel?

With one residual position, the auxiliary prices (2,1,1,0) fill
every output at any peak below 1+q. This forbids positive-price
traffic in a strictly increasing direction.
-/

@[expose] public section

namespace TensorCuts.Shortcut

open Finset

variable {T : Type} [Fintype T] [DecidableEq T] {q : ℝ}

abbrev Slice (T : Type) := T × Fin 4 → T × Bool

def price (a : Fin 4) : ℕ := if a = 0 then 2 else if a = 3 then 0 else 1

def charge (f : Slice T) (y : T × Bool) : ℕ :=
  ∑ x, if f x = y then price x.2 else 0

def Below (q : ℝ) (f : Slice T) : Prop :=
  ∀ y, fiber (fun x => value q x.2) f y < 1+q

variable {f : Slice T}

omit [Fintype T] [DecidableEq T] in
theorem value_min (h0 : 0 < q) (h1 : 11*q ≤ 1) (i : Fin 4) : q ≤ value q i := by
  unfold value
  split_ifs <;> linarith

omit [Fintype T] [DecidableEq T] in
theorem value_price (h0 : 0 < q) (i : Fin 4) :
    (price i : ℝ)*((1-3*q)/2) + (if i = 3 then q else 0) ≤ value q i := by
  fin_cases i <;> norm_num [price, value]
  linarith

theorem paid (h0 : 0 < q) (y : T × Bool) (g : Slice T) :
    (charge g y : ℝ)*((1-3*q)/2) + (∑ t, if g (t,3) = y then q else 0) ≤
      fiber (fun x => value q x.2) g y := by
  have hb : (∑ t, if g (t,3) = y then q else 0) =
      ∑ x, if g x = y then (if x.2 = 3 then q else 0) else 0 := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_four]
  rw [hb, charge, Nat.cast_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases h : g x = y
  · simpa [h] using value_price h0 x.2
  · simp [h]

theorem price_full (h0 : 0 < q) (h1 : 11*q ≤ 1) (cap : Below q f) :
    ∀ y, charge f y = 2 := by
  have two (y) : charge f y ≤ 2 := by
    by_contra! h
    have hz : (3 : ℝ) ≤ (charge f y : ℝ) := by exact_mod_cast h
    have hq : 0 ≤ ∑ t, if f (t,3) = y then q else 0 := by
      exact sum_nonneg fun i _ => by split <;> linarith
    nlinarith [paid h0 y f, cap y, mul_le_mul_of_nonneg_right hz
      (show 0 ≤ (1-3*q)/2 by linarith)]
  have eq : (∑ y, charge f y) = ∑ _ : T × Bool, (2 : ℕ) := by
    unfold charge
    rw [sum_comm]
    simp only [Fintype.sum_ite_eq, Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool]
    simp [price]
  exact fun y => (sum_eq_sum_iff_of_le (s := univ) (fun y _ => two y)).mp eq y (mem_univ y)

theorem exclusive (h0 : 0 < q) (h1 : 11*q ≤ 1) (cap : Below q f)
    {t : T} {x : T × Fin 4} (eq : f (t,0) = f x) : (t,0) = x := by
  by_contra ne
  let w := fun a : T × Fin 4 => if f a = f x then value q a.2 else 0
  have h : 1+q ≤ fiber (fun z => value q z.2) f (f x) := by
    calc
      _ ≤ ∑ z ∈ ({(t,0), x} : Finset (T × Fin 4)), w z := by
        rw [sum_pair ne]
        simp only [w, eq, ↓reduceIte]
        exact add_le_add (by simp [value]) (value_min h0 h1 x.2)
      _ ≤ _ := by
        apply sum_le_univ_sum_of_nonneg
        intro z
        unfold w
        split
        · exact h0.le.trans (value_min h0 h1 z.2)
        · exact le_rfl
  exact (cap (f x)).not_ge h

/-- A level function nondecreasing on the allowed arrows is conserved
on every positive-price input. -/
theorem price_level (h0 : 0 < q) (h1 : 11*q ≤ 1) (cap : Below q f)
    (l : T → ℕ) (mono : ∀ x, l x.1 ≤ l (f x).1)
    (x : T × Fin 4) (pos : 0 < price x.2) : l x.1 = l (f x).1 := by
  have eq : (∑ z : T × Fin 4, price z.2 * l z.1) = ∑ z, price z.2 * l (f z).1 := by
    symm
    calc
      _ = ∑ y : T × Bool, charge f y * l y.1 := by
        unfold charge
        simp_rw [sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        simp [ite_mul]
      _ = _ := by
        simp only [price_full h0 h1 cap, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four]
        simp [price, two_mul, add_assoc]
  have he := (sum_eq_sum_iff_of_le (s := univ)
    (fun z _ => Nat.mul_le_mul_left (price z.2) (mono z))).mp eq x (mem_univ x)
  exact Nat.eq_of_mul_eq_mul_left pos he

def BitOK (f : Slice T) : Prop := ∀ t, (f (t,2)).2 = false ∧ (f (t,3)).2 = true

theorem no_small (h0 : 0 < q) (h1 : 11*q ≤ 1) (cap : Below q f)
    (legal : BitOK f) (l : T → ℕ) (mono : ∀ x, l x.1 ≤ l (f x).1)
    {y : T} (fixed : ∀ i, l y = l (f (y,i)).1 → (f (y,i)).1 = y)
    (z : T) : (f (z,3)).1 ≠ y := by
  have h := fixed 0 (price_level h0 h1 cap l mono (y,0) (by simp [price]))
  have a := fixed 2 (price_level h0 h1 cap l mono (y,2) (by simp [price]))
  have he : (f (y,0)).2 = true := by
    by_contra hc
    have hb : (f (y,0)).2 = false := by cases ht : (f (y,0)).2 <;> simp_all
    have eq := exclusive h0 h1 cap (Prod.ext (h.trans a.symm) (hb.trans (legal y).1.symm))
    simp at eq
  intro hz
  have eq := exclusive h0 h1 cap (Prod.ext (h.trans hz.symm) (he.trans (legal z).2.symm))
  simp at eq

/-- Helper indices 0,1,2,3 stand for u,v,C,D. -/
def Step (fast : Bool) (i j : Fin 4) : Prop :=
  if i = 0 then j = 0 ∨ j = (if fast then 3 else 1)
  else if i = 1 then j = 1 ∨ j = 3 else j = 2 ∨ j = 3

def level (i : Fin 4) := min i.val 2

theorem level_mono {fast : Bool} {i j : Fin 4} (h : Step fast i j) :
    level i ≤ level j := by
  unfold Step at h
  unfold level
  split_ifs at h <;> omega

theorem level_eq {i j : Fin 4} (hi : i.val < 2)
    (he : level i = level j) : j = i := by
  unfold level at he
  omega

def totalLevel {n : ℕ} (t : X n) : ℕ := ∑ k, level (t k)

/-- In the slow graph, an all-u prefix followed by b has no legal
destination at any peak strictly below 1+q. -/
theorem slow_obstruction {n : ℕ} (h0 : 0 < q) (h1 : 11*q ≤ 1)
    (g : Slice (X n)) (ok : BitOK g)
    (arcs : ∀ x k, Step false (x.1 k) ((g x).1 k)) : ¬ Below q g := by
  intro cap
  let u : X n := fun _ => 0
  let y := (g (u,3)).1
  have small (k : Fin n) : (y k).val < 2 := by
    have hy := arcs (u,3) k
    change Step false 0 (y k) at hy
    simp [Step] at hy
    omega
  have inc (x) : totalLevel x.1 ≤ totalLevel (g x).1 :=
    sum_le_sum fun k _ => level_mono (arcs x k)
  have fixed (i) (h : totalLevel y = totalLevel (g (y,i)).1) : (g (y,i)).1 = y := by
    funext k
    have e := (sum_eq_sum_iff_of_le (s := univ)
      (fun t _ => level_mono (arcs (y,i) t))).mp h k (mem_univ k)
    exact level_eq (small k) e
  exact no_small h0 h1 cap ok totalLevel inc fixed u rfl

/-- In a pair of core prefixes one heavy input must take output bit one.
Consequently all four b inputs would have to use the other such slot. -/
theorem first_obstruction (h0 : 0 < q) (h1 : 11*q ≤ 1)
    (g : Slice (Fin 4)) (ok : BitOK g) (arcs : ∀ x, Step true x.1 (g x).1) :
    ¬ Below q g := by
  intro cap
  have inc (x) := level_mono (arcs x)
  have stay (y : Fin 4) (hy : y.val < 2) (i) (he : level y = level (g (y,i)).1) :=
    level_eq hy he
  have dest (t : Fin 4) : (g (t,3)).1 = 2 ∨ (g (t,3)).1 = 3 := by
    have l := no_small h0 h1 cap ok level inc (stay 0 (by decide)) t
    have r := no_small h0 h1 cap ok level inc (stay 1 (by decide)) t
    omega
  have core (x : Fin 4 × Fin 4) (h : 2 ≤ x.1.val) :
      (g x).1 = 2 ∨ (g x).1 = 3 := by
    have ht := inc x
    unfold level at ht
    omega
  have choose : ∃ t, ((g (t,0)).1 = 2 ∨ (g (t,0)).1 = 3) ∧ (g (t,0)).2 = true := by
    have c := core (2,0) (by decide)
    have d := core (3,0) (by decide)
    by_cases h : (g (2,0)).2 = true
    · exact ⟨2, c, h⟩
    by_cases h' : (g (3,0)).2 = true
    · exact ⟨3, d, h'⟩
    have c0 : (g (2,0)).2 = false := Bool.eq_false_iff.mpr h
    have d0 : (g (3,0)).2 = false := Bool.eq_false_iff.mpr h'
    have cd : (g (2,0)).1 ≠ (g (3,0)).1 := by
      intro e
      have := exclusive h0 h1 cap (Prod.ext e (c0.trans d0.symm))
      simp at this
    have cl : (g (2,0)).1 ≠ (g (2,2)).1 := by
      intro e
      have := exclusive h0 h1 cap (Prod.ext e (c0.trans (ok 2).1.symm))
      simp at this
    have dl : (g (3,0)).1 ≠ (g (2,2)).1 := by
      intro e
      have := exclusive h0 h1 cap (Prod.ext e (d0.trans (ok 2).1.symm))
      simp at this
    have l := core (2,2) (by decide)
    omega
  obtain ⟨t, coreT, ht⟩ := choose
  have avoid (i : Fin 4) : (g (t,0)).1 ≠ (g (i,3)).1 := by
    intro e
    have := exclusive h0 h1 cap (Prod.ext e (ht.trans (ok i).2.symm))
    simp at this
  let y := g (0,3)
  have same (i : Fin 4) : g (i,3) = y := by
    refine Prod.ext ?_ ((ok i).2.trans (ok 0).2.symm)
    have := avoid 0
    have := avoid i
    have := dest 0
    have := dest i
    unfold y
    omega
  have h := paid h0 y g
  rw [price_full h0 h1 cap] at h
  simp only [same, ↓reduceIte, Fin.sum_univ_four, Nat.cast_ofNat] at h
  linarith [cap y]

end TensorCuts.Shortcut

end
