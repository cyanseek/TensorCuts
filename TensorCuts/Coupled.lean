module

public import TensorCuts.Profile

/-!
# Three-field budgets with two equal caps

All arguments of capacity are ordinary width exponents.
The intermediate amounts U and V are squared exponents.
-/

@[expose] public section

namespace TensorCuts.Multicut

open scoped RealInnerProductSpace

noncomputable def capacity (a b : ℝ) : ℝ :=
  max ((max 0 (max a b - 1))^2) ((a^2+b^2)/2-1)

theorem cap_nonneg (a b : ℝ) : 0 ≤ capacity a b :=
  (sq_nonneg _).trans (le_max_left _ _)

theorem cap_lt {a b z : ℝ} (hz : 0 < z) :
    capacity a b < z ↔
      (a < 1 + Real.sqrt z ∧ b < 1 + Real.sqrt z) ∧ a^2+b^2 < 2*(z+1) := by
  have hs : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have ht := Real.sq_sqrt hz.le
  have he : (max 0 (max a b - 1))^2 < z ↔
      max 0 (max a b - 1) < Real.sqrt z := by
    have h0 : 0 ≤ max 0 (max a b - 1) := le_max_left _ _
    constructor
    · intro h
      by_contra! bad
      nlinarith [pow_le_pow_left₀ hs.le bad 2]
    · intro h
      linarith only [ht,pow_lt_pow_left₀ h h0 (by decide : (2:ℕ) ≠ 0)]
  rw [capacity, max_lt_iff, he, max_lt_iff, and_iff_right hs, sub_lt_iff_lt_add,
    add_comm (Real.sqrt z), max_lt_iff]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h, by linarith⟩
  · rintro ⟨h,h'⟩
    exact ⟨h, by linarith⟩

def Fits (z a b : ℝ) : Prop :=
  z = 0 ∨ 1 + Real.sqrt z ≤ a ∨ 1 + Real.sqrt z ≤ b ∨ 2*(z+1) ≤ a^2+b^2

theorem fits_iff {z : ℝ} (a b : ℝ) (hz : 0 ≤ z) :
    Fits z a b ↔ z ≤ capacity a b := by
  rcases hz.eq_or_lt with h | h
  · rw [← h]
    exact iff_of_true (Or.inl rfl) (cap_nonneg _ _)
  · rw [← not_lt, cap_lt h]
    unfold Fits
    rw [or_iff_right h.ne']
    simp only [not_and, not_lt]
    constructor
    · rintro (ha|hb|hs) ⟨h₁,h₂⟩
      · exact (h₁.not_ge ha).elim
      · exact (h₂.not_ge hb).elim
      · exact hs
    · intro h0
      by_cases ha : 1 + Real.sqrt z ≤ a
      · exact Or.inl ha
      by_cases hb : 1 + Real.sqrt z ≤ b
      · exact Or.inr (Or.inl hb)
      exact Or.inr (Or.inr (h0 ⟨lt_of_not_ge ha, lt_of_not_ge hb⟩))

def TwoStage (a b c d : ℝ) : Prop :=
  ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ U+V = 4 ∧ Fits U a b ∧ Fits V c d

theorem two_stage_iff (a b c d : ℝ) :
    TwoStage a b c d ↔ 4 ≤ capacity a b + capacity c d := by
  constructor
  · rintro ⟨U,V,hu,hv,he,h1,h2⟩
    rw [← he]
    exact add_le_add ((fits_iff a b hu).mp h1) ((fits_iff c d hv).mp h2)
  · intro h
    let U := min 4 (capacity a b)
    have hu : 0 ≤ U := le_min (by norm_num) (cap_nonneg _ _)
    have hv : 0 ≤ 4-U := sub_nonneg.mpr (min_le_left _ _)
    have hl : 4-capacity c d ≤ U :=
      le_min (sub_le_self _ (cap_nonneg _ _)) (by linarith)
    exact ⟨U, 4-U, hu, hv, by ring, (fits_iff a b hu).mpr (min_le_right _ _),
      (fits_iff c d hv).mpr (by linarith)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pair_gap {u w : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ‖w‖ = 1) (hl : a^2 < ‖u+w‖^2) (hr : b^2 < ‖u-w‖^2) :
    capacity a b ≤ ‖u‖^2 ∧ (u ≠ 0 → capacity a b < ‖u‖^2) := by
  have hs : a^2+b^2 < 2*(‖u‖^2+1) := by
    rw [norm_add_sq_real, hw] at hl
    rw [norm_sub_sq_real, hw] at hr
    linarith
  have h1 : a < 1 + ‖u‖ := by
    have : a < ‖u+w‖ := by nlinarith [norm_nonneg (u+w)]
    linarith [norm_add_le u w]
  have h2 : b < 1 + ‖u‖ := by
    have : b < ‖u-w‖ := by nlinarith [norm_nonneg (u-w)]
    linarith [norm_sub_le u w]
  by_cases hu : u = 0
  · simp only [hu, norm_zero] at hs h1 h2 ⊢
    rw [capacity, max_eq_left (show max a b - 1 ≤ 0 from
      sub_nonpos.mpr (max_le (by linarith) (by linarith)))]
    exact ⟨max_le le_rfl (by linarith),fun h => (h rfl).elim⟩
  · have he : capacity a b < ‖u‖^2 := by
      rw [cap_lt (sq_pos_of_pos (norm_pos_iff.mpr hu)), Real.sqrt_sq (norm_nonneg _)]
      exact ⟨⟨h1,h2⟩,hs⟩
    exact ⟨he.le, fun _ => he⟩

theorem paired_necessary {u v w : E} {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Blocked u v w (a^2) (b^2) (c^2) (d^2)) :
    capacity a b + capacity c d < 4 := by
  obtain ⟨hu,hv,hw,h₁,h₂,h₃,h₄⟩ := h
  have hp := pair_gap ha hb hw h₁ h₂
  have hq := pair_gap hc hd hw h₃ h₄
  have ht : ‖u+v‖^2 + ‖u-v‖^2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hu, hv]
    ring
  rw [← ht]
  by_cases h : u+v = 0
  · have hn : u-v ≠ 0 := by
      intro h0
      rw [h,h0,norm_zero] at ht
      norm_num at ht
    exact add_lt_add_of_le_of_lt hp.1 (hq.2 hn)
  · exact add_lt_add_of_lt_of_le (hp.2 h) hq.1

theorem equal_capacity {a : ℝ} (ha : 0 ≤ a) :
    capacity a a = max 0 (a^2 - 1) := by
  rw [capacity, max_self]
  have he : (a^2+a^2)/2-1 = a^2-1 := by ring
  rw [he]
  by_cases h : a ≤ 1
  · rw [max_eq_left (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)]
  · have h1 : 0 ≤ a - 1 := by linarith
    have h2 : 0 ≤ a^2 - 1 := by nlinarith
    rw [max_eq_right h1, max_eq_right h2, max_eq_right (by nlinarith : (a-1)^2 ≤ a^2-1)]

theorem direction_choice {c d y : ℝ} (hp : 0 < y) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : capacity c d < y) :
    ∃ t : ℝ, -1 < t ∧ t < 1 ∧
      c^2 < y + 1 + 2*Real.sqrt y*t ∧ d^2 < y + 1 - 2*Real.sqrt y*t := by
  obtain ⟨⟨h1,h2⟩,h3⟩ := (cap_lt hp).mp h
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hp
  have hz := Real.sq_sqrt hp.le
  have hl : c^2 - (y+1) < 2*Real.sqrt y := by
    nlinarith only [hz, pow_lt_pow_left₀ h1 hc (by decide : (2:ℕ) ≠ 0)]
  have hr : -(2*Real.sqrt y) < y+1-d^2 := by
    nlinarith only [hz, pow_lt_pow_left₀ h2 hd (by decide : (2:ℕ) ≠ 0)]
  have hi : max (-(2*Real.sqrt y)) (c^2-(y+1)) <
      min (2*Real.sqrt y) (y+1-d^2) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith,hr⟩,hl,by linarith⟩
  obtain ⟨r,hr1,hr2⟩ := exists_between hi
  rw [max_lt_iff] at hr1
  rw [lt_min_iff] at hr2
  have hpos : 0 < 2*Real.sqrt y := by positivity
  refine ⟨r/(2*Real.sqrt y), (lt_div_iff₀ hpos).mpr (by linarith [hr1.1]),
    (div_lt_iff₀ hpos).mpr (by linarith [hr2.1]), ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hpos.ne']
    linarith [hr1.2]
  · rw [mul_div_cancel₀ _ hpos.ne']
    linarith [hr2.2]

theorem two_equal {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∃ u v w : Space, Blocked u v w (a^2) (a^2) (c^2) (d^2)) ↔
      capacity a a + capacity c d < 4 := by
  constructor
  · rintro ⟨u,v,w,h⟩
    exact paired_necessary ha ha hc hd h
  · intro h
    obtain ⟨X,hx,hy⟩ := exists_between (show capacity a a < 4-capacity c d by linarith)
    let Y := 4-X
    have hh : capacity c d < Y := by unfold Y; linarith
    have hx0 := (cap_nonneg a a).trans_lt hx
    have hy0 := (cap_nonneg c d).trans_lt hh
    obtain ⟨t,ht1,ht2,ht3,ht4⟩ := direction_choice hy0 hc hd hh
    rw [equal_capacity ha, max_lt_iff] at hx
    let p := Real.sqrt X
    let q := Real.sqrt Y
    let r := Real.sqrt (1-t^2)
    have he : X+Y = 4 := by unfold Y; ring
    have hp : p^2 = X := Real.sq_sqrt hx0.le
    have hq : q^2 = Y := Real.sq_sqrt hy0.le
    have hr : r^2 = 1-t^2 := Real.sq_sqrt (by nlinarith)
    have hl (u : Space) (h : ‖u‖^2 = 1) : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
    change c^2 < Y + 1 + 2*q*t at ht3
    change d^2 < Y + 1 - 2*q*t at ht4
    refine ⟨point (p/2) (q/2) 0, point (p/2) (-q/2) 0, point 0 t r,
      hl _ ?_, hl _ ?_, hl _ ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp [point, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      linarith only [hp,hq,hr,he,hx.2,ht3,ht4]

theorem exact_alternative {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∃ u v w : Space, Blocked u v w (a^2) (a^2) (c^2) (d^2)) ↔
      ¬ TwoStage a a c d := by
  rw [two_equal ha hc hd, two_stage_iff, not_le]

end TensorCuts.Multicut
