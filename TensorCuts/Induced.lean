module

public import TensorCuts.Banks

/-!
# Exact lookup from induced matchings

The same color is read on the crossed edges (i,l) and (k,j).
We account for all candidates, including missing query edges.
-/

@[expose] public section

namespace TensorCuts.Induced

open Finset

abbrev Paint (d v : ℕ) := Fin d → Fin d → Option (Fin v)

variable {d v : ℕ} {g : Paint d v}

/-- A shared endpoint or a third support edge forbids distinct edges
of the same color. Interchanging the two edges tests the other cross. -/
def Strong (g : Paint d v) : Prop :=
  ∀ i j k l c, g i j ≠ none → g i l = some c → g k j = some c → i = k ∧ j = l

def channel (g : Paint d v) (i j : Fin d) (c : Fin v) : ℕ :=
  if g i j = some c then 1 else 0

def hit (g : Paint d v) (i j k l : Fin d) : ℕ :=
  ∑ c, channel g i l c * channel g k j c

def target (i j k l : Fin d) : ℕ := if i = k ∧ j = l then 1 else 0

theorem hit_none {i j k l : Fin d} (a : g i l = none) : hit g i j k l = 0 := by
  simp [hit, channel, a]

theorem hit_some {i j k l : Fin d} {c : Fin v} (a : g i l = some c) :
    hit g i j k l = channel g k j c := by
  unfold hit
  rw [sum_eq_single_of_mem c (mem_univ c)]
  · simp [channel, a]
  · intro x _ hx
    simp [channel, a, Ne.symm hx]

theorem binary (g : Paint d v) (i j k l : Fin d) :
    hit g i j k l = 0 ∨ hit g i j k l = 1 := by
  cases a : g i l with
  | none => exact Or.inl (hit_none a)
  | some c =>
    rw [hit_some a]
    simp only [channel]
    split <;> simp

theorem exact_on (h : Strong g) {i j : Fin d} (e : g i j ≠ none) (k l : Fin d) :
    hit g i j k l = target i j k l := by
  by_cases ht : i = k ∧ j = l
  · rcases ht with ⟨rfl,rfl⟩
    cases a : g i j with
    | none => exact (e a).elim
    | some c => rw [hit_some a]; simp [target, channel, a]
  · rw [target, ite_eq_right ht]
    cases a : g i l with
    | none => exact hit_none a
    | some c =>
      have b : g k j ≠ some c := fun b => ht (h i j k l c e a b)
      rw [hit_some a, channel, ite_eq_right b]

theorem column_count (h : Strong g) (j : Fin d) (c : Fin v) :
    (∑ k, channel g k j c) ≤ 1 := by
  by_cases he : ∃ k, g k j = some c
  · obtain ⟨u, hu⟩ := he
    have hh (k : Fin d) : channel g k j c = if k = u then 1 else 0 := by
      by_cases hk : k = u
      · simp [channel, hk, hu]
      · have hn : g k j ≠ some c :=
          fun hh => hk (h u j k j c (by simp [hu]) hu hh).1.symm
        simp [channel, hk, hn]
    simp [hh]
  · push Not at he
    simp [channel, he]

theorem row_hits (h : Strong g) (i j : Fin d) :
    (∑ k, ∑ l, hit g i j k l) ≤ d := by
  rw [sum_comm]
  refine le_trans (b := ∑ _ : Fin d, (1 : ℕ)) (sum_le_sum fun l _ => ?_) (by simp)
  cases a : g i l with
  | none => simp only [hit_none a, sum_const_zero, Nat.zero_le]
  | some c => simpa only [hit_some a] using column_count h j c

def bad (g : Paint d v) (i j : Fin d) : ℕ := if g i j = none then 1 else 0

def loss (g : Paint d v) (i j : Fin d) : ℤ :=
  ∑ k, ∑ l, ((hit g i j k l : ℤ) - target i j k l) ^ 2

theorem zero_on (h : Strong g) {i j : Fin d} (e : g i j ≠ none) :
    loss g i j = 0 := by simp [loss, exact_on h e]

theorem loss_identity (g : Paint d v) (i j : Fin d) :
    loss g i j + 1 = ↑(∑ k, ∑ l, hit g i j k l) + 2 * (bad g i j : ℤ) := by
  have hkl (k l : Fin d) :
      ((hit g i j k l : ℤ) - target i j k l) ^ 2 =
        (hit g i j k l : ℤ) +
          (if i = k then if j = l then (2 * (bad g i j : ℤ) - 1) else 0 else 0) := by
    by_cases hi : i = k ∧ j = l
    · rcases hi with ⟨rfl, rfl⟩
      cases a : g i j with
      | none => rw [hit_none a]; norm_num [target, bad, a]
      | some c => rw [hit_some a]; norm_num [target, bad, channel, a]
    · rcases binary g i j k l with h0 | h1
      · rw [h0, target, ite_eq_right hi]
        by_cases h : i = k <;> simp_all
      · rw [h1, target, ite_eq_right hi]
        by_cases h : i = k <;> simp_all
  simp only [loss, hkl, sum_add_distrib, Nat.cast_sum]
  simp
  ring

theorem loss_le (h : Strong g) (i j : Fin d) :
    loss g i j ≤ (d : ℤ) + 1 := by
  have ht := row_hits h i j
  have hl := loss_identity g i j
  have hb : bad g i j ≤ 1 := by unfold bad; split <;> simp
  omega

def size (g : Paint d v) (c : Fin v) : ℕ :=
  ∑ i, ∑ j, channel g i j c

theorem hit_total (g : Paint d v) :
    (∑ i, ∑ j, ∑ k, ∑ l, hit g i j k l) = ∑ c, size g c ^ 2 := by
  unfold hit size
  simp only [sq, sum_mul, mul_sum]
  conv_lhs =>
    enter [2, i, 2, j, 2, k]
    rw [sum_comm]
  conv_lhs =>
    enter [2, i, 2, j]
    rw [sum_comm]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  conv_lhs =>
    enter [2, k]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem total_loss (g : Paint d v) :
    (∑ i, ∑ j, loss g i j) + (d : ℤ) ^ 2 =
      (↑(∑ c, size g c ^ 2) : ℤ) + 2 * ↑(∑ i, ∑ j, bad g i j) := by
  have h := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => loss_identity g i j
  rw [← hit_total]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← Nat.cast_sum, ← mul_sum] at h
  simpa [sq] using h

section Geometry

variable {A : Type} [Fintype A]

def distSq (x z : A → ℤ) : ℤ := ∑ a, (x a - z a) ^ 2

theorem nearest {x z z' c : ℤ} (hc : 0 < c)
    (nearby : 2 * |x-z| ≤ c) (hz : c ∣ z' - z) : (x - z)^2 ≤ (x - z')^2 := by
  obtain ⟨a, ha⟩ := hz
  have hl := le_abs_self (x-z)
  have hr := neg_le_abs (x-z)
  rcases lt_trichotomy a 0 with hn | he | hp
  · have h1 : c * a ≤ c * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : 0 ≤ (x-z') - (x-z) := by omega
    have h3 : 0 ≤ (x-z') + (x-z) := by omega
    nlinarith only [mul_nonneg h2 h3]
  · rw [he, mul_zero] at ha
    rw [show z' = z by omega]
  · have h1 : c * 1 ≤ c * a := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : 0 ≤ (x-z) - (x-z') := by omega
    have h3 : 0 ≤ -(x-z') - (x-z) := by omega
    nlinarith only [mul_nonneg h2 h3]

theorem nearest_sum {x z z' c : A → ℤ} (hc : ∀ a, 0 < c a)
    (nearby : ∀ a, 2 * |x a-z a| ≤ c a) (hz : ∀ a, c a ∣ z' a - z a) :
    distSq x z ≤ distSq x z' :=
  sum_le_sum fun a _ => nearest (hc a) (nearby a) (hz a)

theorem midpoint {x z x' z' : A → ℤ} (hs : ∀ a, x a + z a = x' a + z' a) :
    2 * distSq x z' = distSq x z + distSq x' z' - 2 * distSq x x' := by
  simp only [distSq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h : z' a = x a + z a - x' a := by have := hs a; omega
  rw [h]
  ring

/-- Coordinates x are fixed for each left vertex. The lift z of a right
vertex can depend on both endpoints. Every lift of that right vertex
gives an upper bound on its distance to a different left vertex. -/
theorem shell_strong (g : Paint d v) (x : Fin d → A → ℤ) (z : Fin d → Fin d → A → ℤ)
    (lo hi : ℤ)
    (lower : ∀ i j k, g i j ≠ none → lo ≤ distSq (x i) (z k j))
    (upper : ∀ i j, g i j ≠ none → distSq (x i) (z i j) ≤ hi)
    (center : ∀ i j k l c, g i l = some c → g k j = some c →
      ∀ a, x i a + z i l a = x k a + z k j a)
    (apart : ∀ i j k l c, g i l = some c → g k j = some c →
      ¬(i = k ∧ j = l) → hi - lo < distSq (x i) (x k)) : Strong g := by
  intro i j k l c h a b
  by_contra hn
  have h1 := lower i j k h
  have h2 := upper i l (by simp [a])
  have h3 := upper k j (by simp [b])
  have h4 := midpoint (center i j k l c a b)
  have h5 := apart i j k l c a b hn
  omega

end Geometry

/-- Shrink the crossed bank while keeping the first width zero.
At every supported query the scaled output is the target plus a
nonnegative error with a uniform row bound. The same entrywise error
bound relative to the binary coloring table holds off support. -/
theorem fold_coloring {w n M H : ℕ} (hd : 1 < d) (h : Strong g)
    (hM : 1 < M) (hH : 1 < H) (hm : M ∣ H)
    (hv : v ≤ w * (n + 1)) (hr : d ^ 3 * (v * (M - 1) ^ 2) ≤ H - 1) :
    ∃ (C D : Fold.Bank d w ℕ) (e : Fin d → Fin d → Fin d → Fin d → ℕ),
      (∀ i j k l, (∑ c, C i l c * D j k c) % (M * H ^ n) =
        hit g i j k l * H ^ n + e i j k l) ∧
      (∀ i j, g i j ≠ none → ∀ k l, (∑ c, C i l c * D j k c) % (M * H ^ n) =
        target i j k l * H ^ n + e i j k l) ∧
      (∀ i j k l, d ^ 3 * e i j k l ≤ H ^ n) ∧
      ∀ i j, d * (∑ k, ∑ l, e i j k l) ≤ H ^ n := by
  let Z : Fold.Bank d 0 ℤ := fun _ _ _ => 0
  let U : Fold.Bank d v ℤ := fun i l c => channel g i l c
  let V : Fold.Bank d v ℤ := fun j k c => channel g k j c
  have hb : ∀ i j k l, hit g i j k l < M := by
    intro i j k l
    rcases binary g i j k l with h0 | h1 <;> omega
  have hc : ∀ i j k l, Fold.score Z Z U V i j k l ≡
      (hit g i j k l : ℤ) [ZMOD (M : ℤ)] := by
    intro i j k l
    simp [Fold.score, Z, U, V, hit]
  obtain ⟨A, B, C, D, e, he, he1, he2, _⟩ := Fold.uniform_compile hd hH hm
    (show 0 ≤ 0 * (n + 1) by simp) hv Z Z U V (hit g) hb hc (by simpa using hr)
  have h0 : ∀ i j k l, (∑ c, C i l c * D j k c) % (M * H ^ n) =
        hit g i j k l * H ^ n + e i j k l := by simpa [Fold.score] using he
  refine ⟨C, D, e, h0, ?_, he1, he2⟩
  intro i j hij k l
  rw [h0, exact_on h hij]

end TensorCuts.Induced

end
