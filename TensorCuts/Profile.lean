module

public import TensorCuts.ThreeFields

/-!
# Four independently budgeted banks

The four nonnegative inputs A, B, C, D are squared width exponents.
For A, B, C, D at least 1, a convex combination of the four sign
patterns realizes any energy profile of sum 12. Two shifted crossings
give a complementary allocation when the sum of caps reaches 12.
-/

@[expose] public section

namespace TensorCuts.Multicut

abbrev Coordinates := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E]
variable {A B C D : ℝ}

def Blocked (u v w : E) (A B C D : ℝ) : Prop :=
  ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
  A < ‖u+v+w‖^2 ∧ B < ‖u+v-w‖^2 ∧ C < ‖u-v+w‖^2 ∧ D < ‖u-v-w‖^2

theorem four_weights (x y z t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hs : x+y+z+t = 1) :
    ∃ u v w : Coordinates, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      ‖u+v+w‖^2 = 1+8*x ∧ ‖u+v-w‖^2 = 1+8*y ∧
      ‖u-v+w‖^2 = 1+8*z ∧ ‖u-v-w‖^2 = 1+8*t := by
  let p := Real.sqrt x
  let q := Real.sqrt y
  let r := Real.sqrt z
  let s := Real.sqrt t
  have hp : p^2 = x := Real.sq_sqrt hx
  have hq : q^2 = y := Real.sq_sqrt hy
  have hr : r^2 = z := Real.sq_sqrt hz
  have hu : s^2 = t := Real.sq_sqrt ht
  have hh (a : Coordinates) (h : ‖a‖^2 = 1) : ‖a‖ = 1 := by nlinarith [norm_nonneg a]
  refine ⟨!₂[p,q,r,s], !₂[p,q,-r,-s], !₂[p,-q,r,-s],
    hh _ ?_, hh _ ?_, hh _ ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    linarith only [hp,hq,hr,hu,hs]

theorem low_energy [InnerProductSpace ℝ E] {u v w : E} (h : Blocked u v w A B C D) :
    A+B+C+D < 12 := by
  obtain ⟨hu,hv,hw,h₁,h₂,h₃,h₄⟩ := h
  have he := sum_four u v w
  rw [hu,hv,hw] at he
  linarith

theorem profile_iff (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C) (hd : 1 ≤ D) :
    (∃ u v w : Coordinates, Blocked u v w A B C D) ↔ A+B+C+D < 12 := by
  constructor
  · rintro ⟨u,v,w,h⟩
    exact low_energy h
  · intro h
    let δ := (12-(A+B+C+D))/4
    have hh : 0 < δ := by unfold δ; linarith
    obtain ⟨u,v,w,hu,hv,hw,h₁,h₂,h₃,h₄⟩ :=
      four_weights ((A-1+δ)/8) ((B-1+δ)/8) ((C-1+δ)/8) ((D-1+δ)/8)
        (by linarith) (by linarith) (by linarith) (by linarith) (by unfold δ; ring)
    refine ⟨u,v,w,hu,hv,hw,?_,?_,?_,?_⟩ <;> linarith

theorem split_budget {U : ℝ} (hu : 0 ≤ U) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (h : 2*(U+1) ≤ A+B) :
    ∃ x y : ℝ, 1 ≤ x ∧ x ≤ A ∧ 1 ≤ y ∧ y ≤ B ∧ x+y = 2*(U+1) := by
  by_cases h1 : A ≤ 2*U+1
  · exact ⟨A, 2*(U+1)-A, ha, le_rfl, by linarith, by linarith, by ring⟩
  · exact ⟨2*U+1, 1, by linarith, by linarith, le_rfl, hb, by ring⟩

def Schedule (A B C D : ℝ) : Prop :=
  ∃ U V x y z t : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ U+V = 4 ∧
    1 ≤ x ∧ x ≤ A ∧ 1 ≤ y ∧ y ≤ B ∧ x+y = 2*(U+1) ∧
    1 ≤ z ∧ z ≤ C ∧ 1 ≤ t ∧ t ≤ D ∧ z+t = 2*(V+1)

theorem schedule_iff (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C) (hd : 1 ≤ D) :
    Schedule A B C D ↔ 12 ≤ A+B+C+D := by
  constructor
  · rintro ⟨U,V,x,y,z,t,-,-,he,-,hx,-,hy,hu,-,hz,-,ht,hv⟩
    linarith
  · intro h
    let U := min 4 ((A+B)/2-1)
    let V := 4-U
    have hp : 0 ≤ U := le_min (by norm_num) (by linarith)
    have hq : 0 ≤ V := sub_nonneg.mpr (min_le_left _ _)
    have h1 : 2*(U+1) ≤ A+B := by linarith [show U ≤ (A+B)/2-1 from min_le_right _ _]
    have h2 : 2*(V+1) ≤ C+D := by
      have h3 : 5-(C+D)/2 ≤ U := le_min (by linarith) (by linarith)
      unfold V
      linarith
    obtain ⟨x,y,hx,hx',hy,hy',hxy⟩ := split_budget hp ha hb h1
    obtain ⟨z,t,hz,ht⟩ := split_budget hq hc hd h2
    exact ⟨U,V,x,y,z,t,hp,hq,by unfold V; ring,hx,hx',hy,hy',hxy,hz,ht⟩

theorem alternative (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C) (hd : 1 ≤ D) :
    (∃ u v w : Coordinates, Blocked u v w A B C D) ↔ ¬ Schedule A B C D := by
  rw [profile_iff ha hb hc hd, schedule_iff ha hb hc hd, not_le]

end TensorCuts.Multicut
