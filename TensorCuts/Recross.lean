module

public import TensorCuts.Coupled

/-!
# A second use of internal and external wires

Weights are nonnegative integers in units of 1/10000 of a field exponent.
Each fork is an application of the shifted integral crossing theorem.
The finite checker tests the input edges, both resulting graphs and all
seven terminal colorings. The analytic crossing theorem is external.
-/

@[expose] public section

namespace TensorCuts.Recross

structure Wire where
  a : ℕ
  b : ℕ
  w : ℕ
deriving Inhabited, DecidableEq

structure Net where
  n : ℕ
  edges : List Wire

def seed : Net :=
  ⟨6,[⟨0,1,10000⟩,⟨2,3,10000⟩,⟨4,5,10000⟩]⟩

def nextNet (g : Net) (i j : ℕ) (flip : Bool) (z : ℕ) : Net :=
  let e := g.edges[i]!
  let f := g.edges[j]!
  let c := if flip then f.b else f.a
  let d := if flip then f.a else f.b
  let l := (g.edges.set i ⟨e.a,g.n,e.w⟩).set j ⟨c,g.n,f.w⟩
  ⟨g.n+2,l ++ [⟨e.b,g.n+1,e.w⟩,⟨d,g.n+1,f.w⟩,⟨g.n,g.n+1,z⟩]⟩

def admissible (g : Net) (i j x y : ℕ) : Bool :=
  let e := g.edges[i]!
  let f := g.edges[j]!
  i < g.edges.length && j < g.edges.length && i != j &&
    0 < e.w && 0 < f.w && 0 < x && 0 < y &&
    2*(e.w^2+f.w^2) < x^2+y^2

def cost (g : Net) (mask : ℕ) : ℕ :=
  (g.edges.map fun e => if mask.testBit e.a == mask.testBit e.b then 0 else e.w).sum

structure Limits where
  a : ℕ
  b : ℕ
  c : ℕ

def allowed (l : Limits) (g : Net) (m : ℕ) : Bool :=
  m < 2^g.n && ((m % 64 == 42 && cost g m ≤ l.a) ||
    (m % 64 == 26 && cost g m ≤ l.b) || (m % 64 == 38 && cost g m ≤ l.c))

inductive Plan
| leaf (m : ℕ)
| fork (i j x y : ℕ) (same opposite : Plan)

def check (l : Limits) (g : Net) : Plan → Bool
| .leaf m => allowed l g m
| .fork i j x y a b =>
    admissible g i j x y &&
    check l (nextNet g i j false x) a && check l (nextNet g i j true y) b

/-- Any property closed under cuts and integral crossings follows from a
verified plan, including when the crossed edges are already internal. -/
theorem use_plan {l : Limits} {P : Net → Prop}
    (cut : ∀ g m, allowed l g m = true → P g)
    (join : ∀ g i j x y, admissible g i j x y = true →
      P (nextNet g i j false x) → P (nextNet g i j true y) → P g)
    {g : Net} {p : Plan} (h : check l g p = true) : P g := by
  induction p generalizing g with
  | leaf m => exact cut g m h
  | fork i j x y a b ha hb =>
    simp only [check, Bool.and_eq_true] at h
    exact join g i j x y h.1.1 (ha h.1.2) (hb h.2)

def examplePlan : Plan :=
  .fork 0 1 19578 4089
    (.fork 2 5 25999 17049 (.leaf 682) (.leaf 410))
    (.fork 2 5 13999 6122 (.leaf 678)
      (.fork 0 5 8550 12770
        (.fork 3 8 4410 15999 (.leaf 6490) (.leaf 4714))
        (.fork 8 10 3220 9910 (.leaf 10858) (.leaf 8870))))

def limits : Limits := ⟨25999,17049,13999⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem seven_leaves : check limits seed examplePlan = true := by
  decide +kernel

open TensorCuts.Multicut

theorem earlier_test_fails :
    let a : ℝ := 26/10
    let b : ℝ := 1705/1000
    let c : ℝ := 14/10
    ¬ TwoStage a b c 0 ∧ ¬ TwoStage a c b 0 ∧ ¬ TwoStage a 0 b c := by
  simp only [two_stage_iff, capacity]
  norm_num [max_def]

end TensorCuts.Recross
