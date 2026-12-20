module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Which placements make every bank cheaper than the target?

A bank partitions matched endpoints, giving each hub one endpoint of
every wire. This file concerns the metric cost of the displayed network.
The passage from cost to modular approximation uses external theorems.
-/

@[expose] public section

namespace TensorCuts.Multicut

open Finset
open scoped RealInnerProductSpace

variable {I J E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def price (a b : I → E) : ℝ := ∑ i, ‖a i - b i‖

noncomputable def cost (a b : I → E) (p q : E) (ρ : ℝ) : ℝ :=
  (∑ i, (‖a i - p‖ + ‖b i - q‖)) + ρ * ‖p - q‖

def chooseSide (s : I → Bool) (a b : I → E) (i : I) : E :=
  if s i then a i else b i

def oriented (s : I → Bool) (u : I → E) (i : I) : E :=
  if s i then u i else -u i

omit [Fintype I] [InnerProductSpace ℝ E] in
theorem oriented_unit (s : I → Bool) (u : I → E) (h : ∀ i, ‖u i‖ = 1) (i : I) :
    ‖oriented s u i‖ = 1 := by
  cases hs : s i <;> simp [oriented, hs, h]

/-- A collapsed edge can use the supplied unit direction. -/
theorem direction (e : E) (he : ‖e‖ = 1) (x : E) :
    ∃ v : E, ‖v‖ = 1 ∧ ⟪v, x⟫ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨e, he, by simp [hx]⟩
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm]
    field_simp

theorem via_hubs (a b u : I → E) (hu : ∀ i, ‖u i‖ = 1)
    (hd : ∀ i, ⟪u i, a i - b i⟫ = ‖a i - b i‖) (p q : E) {ρ : ℝ}
    (hρ : ‖∑ i, u i‖ ≤ ρ) :
    price a b ≤ cost a b p q ρ := by
  have hi (i : I) :
      ‖a i - b i‖ ≤ (‖a i - p‖ + ‖b i - q‖) + ⟪u i, p - q⟫ := by
    have hl := real_inner_le_norm (u i) (a i - p)
    have hr := real_inner_le_norm (u i) (q - b i)
    rw [hu i, one_mul, inner_sub_right] at hl
    rw [hu i, one_mul, norm_sub_rev, inner_sub_right] at hr
    rw [← hd i, inner_sub_right, inner_sub_right]
    linarith only [hl, hr]
  unfold price cost
  refine (sum_le_sum (fun i _ => hi i)).trans ?_
  rw [sum_add_distrib, ← sum_inner]
  exact add_le_add_right ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hρ (norm_nonneg _))) _

theorem signed_via (a b u : I → E) (hu : ∀ i, ‖u i‖ = 1)
    (hd : ∀ i, ⟪u i, a i - b i⟫ = ‖a i - b i‖) (p q : E) (s : I → Bool) {ρ : ℝ}
    (hρ : ‖∑ i, oriented s u i‖ ≤ ρ) :
    price a b ≤ cost (chooseSide s a b) (chooseSide s b a) p q ρ := by
  have hh : price a b = price (chooseSide s a b) (chooseSide s b a) := by
    refine sum_congr rfl fun i _ => ?_
    cases hs : s i <;> simp [chooseSide, hs, norm_sub_rev (b i) (a i)]
  rw [hh]
  refine via_hubs _ _ _ (oriented_unit s u hu) ?_ p q hρ
  intro i
  cases hs : s i
  · simp only [oriented, chooseSide, hs, Bool.false_eq_true, ↓reduceIte]
    rw [← neg_sub (a i) (b i), inner_neg_left, inner_neg_right, neg_neg, norm_neg, hd i]
  · simpa [chooseSide, oriented, hs] using hd i

/-- The tangent estimate is global, so no differentiability theorem is needed. -/
theorem spoke (u p : E) (hu : ‖u‖ = 1) :
    ‖u-p‖ + ‖-u - -p‖ ≤ 2 - 2*⟪u,p⟫ + ‖p‖^2 := by
  have hh := norm_sub_sq_real u p
  rw [hu] at hh
  rw [neg_sub_neg, norm_sub_rev p u]
  nlinarith only [hh, sq_nonneg (‖u-p‖ - 1)]

theorem shift (u : I → E) (hu : ∀ i, ‖u i‖ = 1) (p : E) (ρ : ℝ) :
    cost u (-u) p (-p) ρ ≤
      2 * Fintype.card I - 2 * ⟪∑ i, u i, p⟫ +
        Fintype.card I * ‖p‖^2 + 2*ρ*‖p‖ := by
  have hs := sum_le_sum (s := (univ : Finset I)) fun i _ => spoke (u i) p (hu i)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul] at hs
  have hp : ‖p - -p‖ = 2*‖p‖ := by
    rw [sub_neg_eq_add, ← two_smul ℝ p, norm_smul, Real.norm_of_nonneg (by norm_num)]
  unfold cost
  simp only [Pi.neg_apply, hp, sum_add_distrib]
  linarith only [hs]

theorem paired_price (u : I → E) (hu : ∀ i, ‖u i‖ = 1) :
    price u (-u) = 2 * Fintype.card I := by
  have h (i : I) : ‖u i - (-u) i‖ = 2 := by
    rw [Pi.neg_apply, sub_neg_eq_add, ← two_smul ℝ (u i), norm_smul, hu i,
      Real.norm_of_nonneg (by norm_num), mul_one]
  simp only [price, h, sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- A placement realizing a strict saving, with an explicit quadratic margin. -/
theorem move (u : I → E) (hu : ∀ i, ‖u i‖ = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h : ρ < ‖∑ i, u i‖) :
    ∃ p : E, cost u (-u) p (-p) ρ ≤
      price u (-u) - (‖∑ i, u i‖ - ρ)^2 / Fintype.card I := by
  have hn : 0 < ‖∑ i, u i‖ := hρ.trans_lt h
  have hk : 0 < (Fintype.card I : ℝ) := by
    by_contra! bad
    have hz : Fintype.card I = 0 := by exact_mod_cast le_antisymm bad (Nat.cast_nonneg _)
    let _ := Fintype.card_eq_zero_iff.mp hz
    simp at hn
  let t : ℝ := (‖∑ i, u i‖ - ρ) / (Fintype.card I * ‖∑ i, u i‖)
  have ht : 0 < t := div_pos (sub_pos.mpr h) (mul_pos hk hn)
  refine ⟨t • ∑ i, u i, (shift u hu _ ρ).trans ?_⟩
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg ht.le, paired_price u hu]
  apply le_of_eq
  unfold t
  field_simp
  ring

/-- The two-hub test is complete for its own network cost, over arbitrary
terminal positions. The comparison between different banks uses one placement. -/
theorem placement_iff (e : E) (he : ‖e‖ = 1) (s : J → I → Bool)
    (ρ : J → ℝ) (hρ : ∀ j, 0 ≤ ρ j) :
    (∃ a b : I → E, ∀ j, ∃ p q : E,
      cost (chooseSide (s j) a b) (chooseSide (s j) b a) p q (ρ j) < price a b) ↔
    (∃ u : I → E, (∀ i, ‖u i‖ = 1) ∧ ∀ j, ρ j < ‖∑ i, oriented (s j) u i‖) := by
  constructor
  · rintro ⟨a, b, h⟩
    choose u hu hd using fun i => direction e he (a i - b i)
    refine ⟨u, hu, fun j => ?_⟩
    obtain ⟨p,q,h1⟩ := h j
    exact lt_of_not_ge fun h2 => h1.not_ge (signed_via a b u hu hd p q (s j) h2)
  · rintro ⟨u, hu, h⟩
    refine ⟨u, -u, fun j => ?_⟩
    let w := oriented (s j) u
    have hw : ∀ i, ‖w i‖ = 1 := oriented_unit (s j) u hu
    have hj : ρ j < ‖∑ i, w i‖ := h j
    obtain ⟨p, hp⟩ := move w hw (hρ j) hj
    have hl : chooseSide (s j) u (-u) = w := by
      funext i
      simp [chooseSide, w, oriented]
    have hr : chooseSide (s j) (-u) u = -w := by
      funext i
      cases hs : s j i <;> simp [chooseSide, w, oriented, hs]
    have hne : Nonempty I := by
      by_contra! hn
      simpa using ((hρ j).trans_lt hj)
    have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    refine ⟨p, -p, ?_⟩
    rw [hl, hr, paired_price u hu, ← paired_price w hw]
    exact hp.trans_lt (sub_lt_self _ (div_pos (sq_pos_of_pos (sub_pos.mpr hj)) hc))

end TensorCuts.Multicut
