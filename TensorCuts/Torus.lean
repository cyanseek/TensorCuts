module

public import TensorCuts.Shell

/-!
# Concentration and uniform marginals of a finite torus shell

The second moment is a direct finite-sum argument. Swapping a single
coordinate between two independent inputs kills the mixed terms.
-/

@[expose] public section

namespace TensorCuts.Induced

open Finset

theorem translate_coord {m : ℕ} [NeZero m] (x y : Fin m) :
    ((x.val : ℤ) - lift m x y)^2 =
      ((0 : ℤ) - lift m 0 (y-x))^2 := by
  have hc : ((y-x).val : ℤ) = if x ≤ y then (y.val : ℤ) - x.val
      else (m : ℤ) + y.val - x.val := by
    split
    next h => rw [Fin.sub_val_of_le h]; omega
    next h => rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]; omega
  have same : (x.val : ℤ) - lift m x y = 0 - lift m 0 (y-x) ∨
      (x.val : ℤ) - lift m x y = -(0 - lift m 0 (y-x)) := by
    unfold lift
    simp only [Fin.val_zero, Nat.cast_zero]
    split_ifs at * <;> omega
  rcases same with h|h <;> rw [h]
  ring

variable {A : Type} [Fintype A] {c : A → ℕ} [∀ a, NeZero (c a)]

theorem translate (x y : Point c) : torus x y = torus 0 (y-x) := by
  refine sum_congr rfl fun a _ => ?_
  exact translate_coord (x a) (y a)

variable [DecidableEq A]

def exchange (a : A) (p : Point c × Point c) : Point c × Point c :=
  (Function.update p.1 a (p.2 a), Function.update p.2 a (p.1 a))

omit [∀ a, NeZero (c a)] [Fintype A] in
theorem exchange_twice (a : A) (p : Point c × Point c) :
    exchange a (exchange a p) = p := by
  simp [exchange]

noncomputable def avg {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card X

theorem centered {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    ∑ x, (f x - avg f) = 0 := by
  have hx : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
  unfold avg
  rw [mul_div_cancel₀ _ hx, sub_self]

noncomputable def term (a : A) (x : Point c) : ℝ :=
  (((0 : ℤ) - lift (c a) 0 (x a))^2 : ℤ)

noncomputable def dev (a : A) (x : Point c) : ℝ :=
  term a x - avg (term (c := c) a)

theorem cross_zero (a b : A) (hab : a ≠ b) :
    ∑ x : Point c, dev a x * dev b x = 0 := by
  let e : Point c × Point c ≃ Point c × Point c :=
    ⟨exchange a, exchange a, exchange_twice a, exchange_twice a⟩
  let g (p : Point c × Point c) := dev a p.1 * dev b p.1
  have hh (x y : Point c) : g (e (x,y)) = dev a y * dev b x := by
    simp [g, e, exchange, dev, term, Function.update_of_ne (Ne.symm hab)]
  have h := e.sum_comp g
  simp only [Fintype.sum_prod_type, hh] at h
  change (∑ x, ∑ y, dev a y * dev b x) = ∑ x : Point c, ∑ _ : Point c, dev a x * dev b x at h
  have h0 : ∑ y : Point c, dev a y = 0 := centered _
  simp only [← sum_mul, h0, zero_mul, sum_const_zero, sum_const, card_univ, nsmul_eq_mul] at h
  simp only [mul_assoc, ← mul_sum] at h
  have hp : (Fintype.card (Point c) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp h.symm).resolve_left hp

theorem second_moment {J X : Type} [Fintype J] [Fintype X] (f : J → X → ℝ)
    (ho : ∀ a b, a ≠ b → ∑ x, f a x * f b x = 0) :
    (∑ x, (∑ a, f a x)^2) = ∑ a, ∑ x, (f a x)^2 := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, sum_eq_single_of_mem a (mem_univ a)]
  intro b _ hb
  exact ho b a hb

theorem dev_sq (K : ℕ) (hc : ∀ a, c a ≤ K) (a : A) (x : Point c) :
    (dev a x)^2 ≤ (K : ℝ)^4 := by
  have h (y : Point c) : 0 ≤ term a y ∧ term a y ≤ (K : ℝ)^2 := by
    have hl := lift_close (0 : Fin (c a)) (y a)
    simp only [Fin.val_zero, Nat.cast_zero] at hl
    have hle : |(0 : ℤ) - lift (c a) 0 (y a)| ≤ K := by have := hc a; omega
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs] at h2
    unfold term
    exact ⟨by positivity, by exact_mod_cast h2⟩
  let f := term (c := c) a
  have h1 : 0 ≤ avg f := div_nonneg (sum_nonneg fun i _ => (h i).1) (by positivity)
  have hp : (0 : ℝ) < Fintype.card (Point c) := by exact_mod_cast Fintype.card_pos
  have h2 : avg f ≤ (K : ℝ)^2 := by
    rw [avg, div_le_iff₀ hp]
    refine le_trans (b := ∑ _ : Point c, (K : ℝ)^2) (sum_le_sum fun i _ => (h i).2) ?_
    simp [mul_comm]
  have h3 : |f x - avg f| ≤ (K : ℝ)^2 := by
    rw [abs_le]
    have hh : 0 ≤ f x ∧ f x ≤ (K : ℝ)^2 := h x
    constructor <;> linarith
  have hh := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs, ← pow_mul] at hh
  exact hh

noncomputable def mean (c : A → ℕ) [∀ a, NeZero (c a)] : ℝ :=
  ∑ a, avg (term (c := c) a)

theorem variance (K : ℕ) (hc : ∀ a, c a ≤ K) :
    (∑ x : Point c, ((torus 0 x : ℝ) - mean c)^2) ≤
      (Fintype.card A : ℝ) * (Fintype.card (Point c) : ℝ) * K^4 := by
  have hh (x : Point c) : (torus 0 x : ℝ) - mean c = ∑ a, dev a x := by
    simp only [torus, distSq, coord, nearLift, mean, dev, term, Int.cast_sum, sum_sub_distrib]
    rfl
  simp_rw [hh]
  rw [second_moment _ cross_zero]
  refine le_trans (b := ∑ _ : A, ∑ _ : Point c, (K : ℝ)^4)
    (sum_le_sum fun a _ => sum_le_sum fun x _ => dev_sq K hc a x) ?_
  simp [mul_assoc]

def inBand (lo hi : ℤ) (x : Point c) : Prop := lo ≤ torus 0 x ∧ torus 0 x ≤ hi

instance (lo hi : ℤ) (x : Point c) : Decidable (inBand lo hi x) := by
  unfold inBand
  infer_instance

def degree (c : A → ℕ) [∀ a, NeZero (c a)] (lo hi : ℤ) : ℕ :=
  #(univ.filter (inBand (c := c) lo hi))

theorem tails (K : ℕ) (hc : ∀ a, c a ≤ K) (w : ℝ) (hw : 0 ≤ w) :
    ((Fintype.card (Point c) : ℝ) - degree c ⌈mean c - w⌉ ⌊mean c + w⌋) * w^2 ≤
      (Fintype.card A : ℝ) * (Fintype.card (Point c) : ℝ) * K^4 := by
  let p := inBand (c := c) ⌈mean c - w⌉ ⌊mean c + w⌋
  have he : (Fintype.card (Point c) : ℝ) - degree c ⌈mean c - w⌉ ⌊mean c + w⌋ =
      ∑ x, if ¬p x then (1 : ℝ) else 0 := by
    rw [sum_boole, sub_eq_iff_eq_add]
    have hh := card_filter_add_card_filter_not (s := univ) p
    rw [card_univ] at hh
    change (Fintype.card (Point c) : ℝ) = _ + (#(univ.filter p) : ℝ)
    rw [add_comm]
    exact_mod_cast hh.symm
  rw [he, sum_mul]
  refine le_trans (sum_le_sum fun x _ => ?_) (variance K hc)
  split
  next hn =>
    rw [one_mul]
    have hle : w ≤ |(torus 0 x : ℝ) - mean c| := by
      by_contra! h
      rw [abs_lt] at h
      apply hn
      unfold p inBand
      rw [Int.ceil_le, Int.le_floor]
      constructor <;> linarith
    simpa using pow_le_pow_left₀ hw hle 2
  next => rw [zero_mul]; exact sq_nonneg _

variable {d : ℕ}

theorem regular {u : ℕ} {g : Paint d u} {lo hi : ℤ} (x : Fin d ≃ Point c)
    (hg : ∀ i j, g i j ≠ none ↔ lo ≤ torus (x i) (x j) ∧ torus (x i) (x j) ≤ hi) :
    (∀ i, #(univ.filter fun j => g i j ≠ none) = degree c lo hi) ∧
    ∀ j, #(univ.filter fun i => g i j ≠ none) = degree c lo hi := by
  let good (y : Point c) := if inBand lo hi y then (1 : ℕ) else 0
  have hdeg : ∑ y, good y = degree c lo hi := by simp [good, sum_boole, degree]
  have he (i j) : (if g i j ≠ none then 1 else 0) = good (x j - x i) := by
    have hi' : g i j ≠ none ↔ inBand lo hi (x j - x i) := by
      unfold inBand
      rw [← translate, hg]
    simp only [good, hi']
  constructor
  · intro i
    rw [← hdeg, ← (x.trans (Equiv.subRight (x i))).sum_comp]
    refine Eq.trans ?_ (sum_congr rfl fun j (_ : j ∈ univ) => he i j)
    simp only [sum_boole, Nat.cast_id]
  · intro j
    rw [← hdeg, ← (x.trans (Equiv.subLeft (x j))).sum_comp]
    refine Eq.trans ?_ (sum_congr rfl fun i (_ : i ∈ univ) => he i j)
    simp only [sum_boole, Nat.cast_id]

noncomputable def radius (c : A → ℕ) [∀ a, NeZero (c a)] (w : ℝ) : ℕ :=
  (⌊mean c + w⌋ - ⌈mean c - w⌉).toNat

theorem radius_le (c : A → ℕ) [∀ a, NeZero (c a)] {w : ℝ} (hw : 0 ≤ w) :
    (radius c w : ℝ) ≤ 2*w := by
  unfold radius
  by_cases h : 0 ≤ ⌊mean c + w⌋ - ⌈mean c - w⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h, Int.cast_sub]
    linarith [Int.floor_le (mean c + w), Int.le_ceil (mean c - w)]
  · rw [Int.toNat_eq_zero.mpr (by omega)]
    simp [hw]

omit [∀ a, NeZero (c a)] in
theorem budget_eq (x : Fin d ≃ Point c) (r : ℕ) :
    budget c r = 3 ^ Fintype.card A * d * ((∑ a, c a) + 1)^r := by
  have hcard : (∏ a, c a) = d := by
    simpa [Point, Fintype.card_pi] using (Fintype.card_congr x.symm)
  simp [budget, prod_mul_distrib, hcard]

/-- A crossed bank with an explicit width, regular support, controlled
missing fraction, and zero squared loss at each supported query. -/
theorem regular_lookup (x : Fin d ≃ Point c)
    (K : ℕ) (hc : ∀ a, c a ≤ K) (w : ℝ) (hw : 0 ≤ w) :
    ∃ (g : Paint d (budget c (radius c w))) (r : ℕ), Strong g ∧
      (∀ i, #(univ.filter fun j => g i j ≠ none) = r) ∧
      (∀ j, #(univ.filter fun i => g i j ≠ none) = r) ∧
      ((d : ℝ) - r) * w^2 ≤ (Fintype.card A : ℝ) * d * K^4 ∧
      (∀ i j, g i j ≠ none → loss g i j = 0) ∧
      ∀ i j, loss g i j ≤ (d : ℤ) + 1 := by
  have hcard : Fintype.card (Point c) = d := by
    rw [← Fintype.card_congr x, Fintype.card_fin]
  have hd : 0 < d := hcard ▸ Fintype.card_pos (α := Point c)
  obtain ⟨g,hs,hg⟩ := torus_coloring hd x ⌈mean c - w⌉ ⌊mean c + w⌋
  obtain ⟨r1,r2⟩ := regular x hg
  refine ⟨g, degree c ⌈mean c - w⌉ ⌊mean c + w⌋, hs, r1,r2, ?_,
    fun _ _ h => zero_on hs h, loss_le hs⟩
  simpa only [hcard] using tails K hc w hw

end TensorCuts.Induced

end
