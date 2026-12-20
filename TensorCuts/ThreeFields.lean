module

public import TensorCuts.Placement
public import Mathlib.Tactic.FinCases

/-!
# Three fields and one exceptional bank

The symbols a and c bound log widths divided by the log alphabet size.
This file proves the exact signed-vector test and the feasibility of
the two successive squared-width allocations. The integral shifted
crossing construction itself is an external mathematical input.
-/

@[expose] public section

namespace TensorCuts.Multicut

open scoped RealInnerProductSpace
open Finset

abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Triple (u v w : E) (a c : ℝ) : Prop :=
  ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
    a < ‖u+v+w‖ ∧ c < ‖u+v-w‖ ∧ c < ‖u-v+w‖ ∧ c < ‖u-v-w‖

theorem sum_four (u v w : E) :
    ‖u+v+w‖^2 + ‖u+v-w‖^2 + ‖u-v+w‖^2 + ‖u-v-w‖^2 =
      4*(‖u‖^2 + ‖v‖^2 + ‖w‖^2) := by
  simp only [norm_add_sq_real, norm_sub_sq_real]
  ring

theorem necessary {u v w : E} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : Triple u v w a c) : a < 3 ∧ a^2 + 3*c^2 < 12 := by
  obtain ⟨hu,hv,hw,h1,h2,h3,h4⟩ := h
  constructor
  · linarith only [hu,hv,hw,h1,norm_add_le u v, norm_add_le (u+v) w]
  · have he := sum_four u v w
    rw [hu, hv, hw] at he
    linarith only [he, pow_lt_pow_left₀ h1 ha (by decide : (2:ℕ) ≠ 0),
      pow_lt_pow_left₀ h2 hc (by decide : (2:ℕ) ≠ 0),
      pow_lt_pow_left₀ h3 hc (by decide : (2:ℕ) ≠ 0),
      pow_lt_pow_left₀ h4 hc (by decide : (2:ℕ) ≠ 0)]

noncomputable def point (x y z : ℝ) : Space := !₂[x,y,z]

theorem equilateral (z : ℝ) (hl : -1/2 ≤ z) (hr : z ≤ 1) :
    ∃ u v w : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      ‖u+v+w‖^2 = 3+6*z ∧ ‖u+v-w‖^2 = 3-2*z ∧
      ‖u-v+w‖^2 = 3-2*z ∧ ‖u-v-w‖^2 = 3-2*z := by
  let t := Real.sqrt (1 + 2*z)
  let r := Real.sqrt (1 - z)
  let x := (t + 2*r)/3
  let y := (t - r)/3
  have ht : t^2 = 1 + 2*z := Real.sq_sqrt (by linarith)
  have hr' : r^2 = 1 - z := Real.sq_sqrt (by linarith)
  have hh (u : Space) (h : ‖u‖^2 = 1) : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  refine ⟨point x y y, point y x y, point y y x, hh _ ?_, hh _ ?_, hh _ ?_,
    ?_, ?_, ?_, ?_⟩
  all_goals
    simp [point, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, x, y, sq_abs]
    linarith only [ht, hr']

theorem triple_iff {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∃ u v w : Space, Triple u v w a c) ↔ a < 3 ∧ a^2 + 3*c^2 < 12 := by
  constructor
  · rintro ⟨u,v,w,h⟩
    exact necessary ha hc h
  · rintro ⟨h1,h2⟩
    let z := (a^2 - 3)/6
    have l : -1/2 ≤ z := by unfold z; nlinarith
    have h3 : z < 1 := by unfold z; nlinarith
    have h4 : z < (3-c^2)/2 := by unfold z; linarith
    obtain ⟨t,ht,hb⟩ := exists_between (lt_min h3 h4)
    obtain ⟨u,v,w,hu,hv,hw,g1,g2,g3,g4⟩ := equilateral t (l.trans ht.le)
      (hb.le.trans (min_le_left _ _))
    have ga : a^2 < 3+6*t := by unfold z at ht; linarith
    have gc : c^2 < 3-2*t := by linarith [hb.trans_le (min_le_right _ _)]
    refine ⟨u,v,w,hu,hv,hw,?_,?_,?_,?_⟩
    · nlinarith [norm_nonneg (u+v+w)]
    · nlinarith [norm_nonneg (u+v-w)]
    · nlinarith [norm_nonneg (u-v+w)]
    · nlinarith [norm_nonneg (u-v-w)]

/-- The first squared cost split is U,V. The two later splits are
(A,y) and (y,y). The endpoint A=0 has U=1 and y=4, allowing the
other orientation to enumerate two labels without the missing bank. -/
def Allocation (A C U V y : ℝ) : Prop :=
  1 ≤ U ∧ 0 < V ∧ 0 < y ∧ y ≤ C ∧ U+V = 4 ∧
    A+y = 2*(U+1) ∧ 2*y = 2*(V+1) ∧ (A = 0 → U = 1 ∧ y = 4)

theorem allocate {A C : ℝ} (ha : 0 ≤ A) (hs : A < 9) :
    (∃ U V y, Allocation A C U V y) ↔ 12 ≤ A + 3*C := by
  constructor
  · rintro ⟨U,V,y,-,-,-,hy,he,hu,hv,-⟩
    linarith
  · intro h
    refine ⟨1 + A/3, 3 - A/3, (12-A)/3, ?_⟩
    unfold Allocation
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hx => ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · ring
    · ring
    · ring
    · constructor <;> linarith

/-- Index all four splits by the two last signs. -/
def pattern (s : Bool × Bool) : Fin 3 → Bool := ![true, s.1, s.2]

def budget (a c : ℝ) (s : Bool × Bool) : ℝ := if s.1 && s.2 then a else c

omit [InnerProductSpace ℝ E] in
theorem patterns_iff (u : Fin 3 → E) (a c : ℝ) :
    ((∀ i, ‖u i‖ = 1) ∧ ∀ s, budget a c s < ‖∑ i, oriented (pattern s) u i‖) ↔
      Triple (u 0) (u 1) (u 2) a c := by
  have step (s : Bool × Bool) :
      ∑ i, oriented (pattern s) u i =
        u 0 + (if s.1 then u 1 else -u 1) + (if s.2 then u 2 else -u 2) := by
    rcases s with ⟨x,y⟩
    cases x <;> cases y <;> simp [Fin.sum_univ_three, oriented, pattern]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h 0, h 1, h 2, ?_, ?_, ?_, ?_⟩
    · simpa [step,budget] using k (true,true)
    · simpa [step,budget,sub_eq_add_neg] using k (true,false)
    · simpa [step,budget,sub_eq_add_neg] using k (false,true)
    · simpa [step,budget,sub_eq_add_neg] using k (false,false)
  · rintro ⟨h0,h1,h2,ha,hb,hc,hd⟩
    constructor
    · intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · rintro ⟨x,y⟩
      rw [step]
      cases x <;> cases y <;>
        simp [budget, ← sub_eq_add_neg, ha, hb, hc, hd]

/-- A geometric separation in three dimensions with arbitrary terminal
positions is possible exactly in the indicated open region. -/
theorem four_banks {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∃ x y : Fin 3 → Space, ∀ s : Bool × Bool, ∃ p q : Space,
      cost (chooseSide (pattern s) x y) (chooseSide (pattern s) y x) p q (budget a c s)
        < price x y) ↔ a < 3 ∧ a^2 + 3*c^2 < 12 := by
  have he : ‖point 1 0 0‖ = 1 := by
    have ht : ‖point 1 0 0‖^2 = 1 := by simp [point, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith [norm_nonneg (point 1 0 0)]
  have hn (s : Bool × Bool) : 0 ≤ budget a c s := by
    unfold budget
    split <;> assumption
  rw [placement_iff _ he pattern _ hn, ← triple_iff ha hc]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u 0,u 1,u 2,(patterns_iff u a c).mp h⟩
  · rintro ⟨u,v,w,h⟩
    exact ⟨![u,v,w], (patterns_iff _ a c).mpr h⟩

theorem missing_direct {c : ℝ} (hc : 0 ≤ c) :
    (∃ u v w : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      c < ‖u+v-w‖ ∧ c < ‖u-v+w‖ ∧ c < ‖u-v-w‖) ↔ c < 2 := by
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,h₁,h₂,h₃⟩
    have he := sum_four u v w
    rw [hu,hv,hw] at he
    have h4 : 3*c^2 < 12 := by
      linarith only [he, sq_nonneg ‖u+v+w‖,
        pow_lt_pow_left₀ h₁ hc (by decide : (2:ℕ) ≠ 0),
        pow_lt_pow_left₀ h₂ hc (by decide : (2:ℕ) ≠ 0),
        pow_lt_pow_left₀ h₃ hc (by decide : (2:ℕ) ≠ 0)]
    nlinarith
  · intro h
    obtain ⟨u,v,w,hu,hv,hw,-,g₁,g₂,g₃⟩ :=
      equilateral (-1/2) le_rfl (by norm_num)
    refine ⟨u,v,w,hu,hv,hw,?_,?_,?_⟩
    · nlinarith [norm_nonneg (u+v-w)]
    · nlinarith [norm_nonneg (u-v+w)]
    · nlinarith [norm_nonneg (u-v-w)]

end TensorCuts.Multicut
