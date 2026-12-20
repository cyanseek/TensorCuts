module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Tactic.Ring

/-!
# Polynomial certificates for a masked four-signal system

Two disjoint heavy edges have mass a+b. The other four edges
alternate between a and b around the cycle. An input word is
a base-six integer, a signal word a base-four integer. For each
signal we list exactly the inputs assigned to it.
-/

@[expose] public section

namespace TensorCuts.BalanceGraph

def allowed (x y : ℕ) : Bool :=
  match x with
  | 0 => y == 0 || y == 1
  | 1 => y == 2 || y == 3
  | 2 => y == 0 || y == 2
  | 3 => y == 0 || y == 3
  | 4 => y == 1 || y == 2
  | _ => y == 1 || y == 3

def compatible : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, x, y => allowed (x%6) (y%4) && compatible n (x/6) (y/4)

noncomputable def mass (a b : ℝ) (x : ℕ) : ℝ :=
  if x < 2 then a+b else if x = 2 ∨ x = 5 then a else b

noncomputable def weight (a b : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, x => mass a b (x%6) * weight a b n (x/6)

abbrev Monomials := List (ℕ × ℕ)

def upA (m : ℕ × ℕ) := (m.1+1, m.2)
def upB (m : ℕ × ℕ) := (m.1, m.2+1)

def terms : ℕ → ℕ → Monomials
  | 0, _ => [(0,0)]
  | n+1, x =>
    let s := terms n (x/6)
    if x%6 < 2 then s.map upA ++ s.map upB
    else if x%6 = 2 ∨ x%6 = 5 then s.map upA else s.map upB

noncomputable def eval (a b : ℝ) (s : Monomials) :=
  (s.map fun z => a^z.1 * b^z.2).sum

theorem eval_add (a b : ℝ) (s t : Monomials) :
    eval a b (s ++ t) = eval a b s + eval a b t := by
  simp [eval]

theorem eval_a (a b : ℝ) (s : Monomials) :
    eval a b (s.map upA) = a * eval a b s := by
  induction s with
  | nil => simp [eval]
  | cons x xs ih =>
    simp only [eval, List.map_cons, List.sum_cons, upA, pow_succ] at ih ⊢
    rw [ih]
    ring

theorem eval_b (a b : ℝ) (s : Monomials) :
    eval a b (s.map upB) = b * eval a b s := by
  induction s with
  | nil => simp [eval]
  | cons x xs ih =>
    simp only [eval, List.map_cons, List.sum_cons, upB, pow_succ] at ih ⊢
    rw [ih]
    ring

theorem expansion (a b : ℝ) (n x : ℕ) :
    eval a b (terms n x) = weight a b n x := by
  induction n generalizing x with
  | zero => simp [eval, terms, weight]
  | succ n ih =>
    simp only [terms, weight, mass]
    split_ifs <;> simp only [eval_add, eval_a, eval_b, ih]
    ring

theorem fiber_sum (a b : ℝ) (n : ℕ) (s : List ℕ) :
    eval a b (s.flatMap (terms n)) = (s.map (weight a b n)).sum := by
  induction s with
  | nil => simp [eval]
  | cons x xs ih =>
    rw [List.flatMap_cons, eval_add, expansion, ih, List.map_cons, List.sum_cons]

theorem all_heavy (a b : ℝ) (n : ℕ) : weight a b n 0 = (a+b)^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih => simp [weight, mass, ih, pow_succ']


abbrev Table := List (ℕ × List ℕ)

/-- One row per destination, each input exactly once, all edges
legal, and the right polynomial in every row. -/
def Checked (n : ℕ) (table : Table) : Prop :=
  (table.map Prod.fst).Perm (List.range (4^n)) ∧
  (table.flatMap Prod.snd).Perm (List.range (6^n)) ∧
  ∀ r ∈ table, (∀ x ∈ r.2, compatible n x r.1 = true) ∧
    (r.2.flatMap (terms n)).Perm (terms n 0)

def Balanced (n : ℕ) (table : Table) (a b : ℝ) : Prop :=
  (table.map Prod.fst).Perm (List.range (4^n)) ∧
  (table.flatMap Prod.snd).Perm (List.range (6^n)) ∧
  ∀ r ∈ table, (∀ x ∈ r.2, compatible n x r.1 = true) ∧
    (r.2.map (weight a b n)).sum = (a+b)^n

theorem checked_sound {n : ℕ} {t : Table} (ok : Checked n t) (a b : ℝ) :
    Balanced n t a b := by
  refine ⟨ok.1, ok.2.1, fun row mem => ⟨(ok.2.2 row mem).1, ?_⟩⟩
  have eq : eval a b (row.2.flatMap (terms n)) = eval a b (terms n 0) :=
    ((ok.2.2 row mem).2.map (fun z : ℕ × ℕ => a^z.1 * b^z.2)).sum_eq
  rw [fiber_sum, expansion, all_heavy] at eq
  exact eq


def square : Table := [
  (0, [14, 15, 20, 21]),
  (1, [5, 18]),
  (2, [2, 4]),
  (3, [3, 17, 23]),
  (4, [26, 27, 32, 33]),
  (5, [0]),
  (6, [1]),
  (7, [25, 29, 35]),
  (8, [12, 24]),
  (9, [6]),
  (10, [13, 16, 28]),
  (11, [7]),
  (12, [8, 9]),
  (13, [22, 30, 34]),
  (14, [10, 31]),
  (15, [11, 19])
]

def cube : Table := [
  (0, [21, 75, 84, 120]),
  (1, [0]),
  (2, [16, 74, 88, 112, 124]),
  (3, [1]),
  (4, [2, 108]),
  (5, [4, 5]),
  (6, [97, 104, 109, 140]),
  (7, [27, 31, 141, 143]),
  (8, [14, 15, 98, 99, 132]),
  (9, [89, 96, 101, 114]),
  (10, [10, 79]),
  (11, [83, 119, 121, 133]),
  (12, [20, 102, 116, 126]),
  (13, [18, 30]),
  (14, [7]),
  (15, [11, 33, 93, 129]),
  (16, [12, 147, 198]),
  (17, [149, 166, 167, 180]),
  (18, [19, 146, 193]),
  (19, [3, 23, 185]),
  (20, [24, 26, 212, 213]),
  (21, [29, 148, 174, 209, 215]),
  (22, [32, 145, 175]),
  (23, [25, 181]),
  (24, [150, 188, 204]),
  (25, [17, 28, 156, 160, 196]),
  (26, [151, 158, 190, 194]),
  (27, [13, 157, 171, 207]),
  (28, [6]),
  (29, [34, 154, 178, 179, 191]),
  (30, [8, 22, 202, 214]),
  (31, [9, 35, 155]),
  (32, [38, 87, 159, 164, 165]),
  (33, [52, 53, 58, 90]),
  (34, [55, 56, 86, 92]),
  (35, [39, 73]),
  (36, [72, 168, 170, 176]),
  (37, [76, 77, 144]),
  (38, [62, 64, 70, 103]),
  (39, [41, 105, 169, 177]),
  (40, [42]),
  (41, [47, 100, 161, 172, 173]),
  (42, [61, 85, 152]),
  (43, [43]),
  (44, [78, 81, 162]),
  (45, [54, 94, 95, 106, 107]),
  (46, [80, 82, 91, 163]),
  (47, [67, 69, 153]),
  (48, [111, 122, 128, 192, 200, 201]),
  (49, [36]),
  (50, [40, 182, 199]),
  (51, [57, 59, 183, 195, 197]),
  (52, [60, 68, 110]),
  (53, [113, 136, 137, 184, 210]),
  (54, [37]),
  (55, [63, 65, 71, 205]),
  (56, [50, 123, 134, 135, 189, 206]),
  (57, [48, 118, 125, 208]),
  (58, [49, 115]),
  (59, [51, 117, 187]),
  (60, [45, 186]),
  (61, [66, 130, 138, 142]),
  (62, [44, 46]),
  (63, [127, 131, 139, 203, 211])
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem square_checked : Checked 2 square := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem cube_checked : Checked 3 cube := by
  unfold Checked
  decide +kernel

/-- The same tables work simultaneously at every choice of a and b. -/
theorem square_and_cube (a b : ℝ) : Balanced 2 square a b ∧ Balanced 3 cube a b :=
  ⟨checked_sound square_checked a b, checked_sound cube_checked a b⟩

end TensorCuts.BalanceGraph

end
