module

public import TensorCuts.Nested
public import TensorCuts.Divisible

/-!
# Counting every lost rank by diagonal scaling

Rescale rows and columns separately. At each unspecified entry the row
shift pays for the denominator. On prescribed entries the shifts must
preserve a common wrap. Missing directions then use up diagonal bits.
-/

@[expose] public section

namespace TensorCuts.Masked

open Finset Matrix TensorCuts.Filtering TensorCuts.MatrixBound

variable {V : Type} [Fintype V] [DecidableEq V] {H : V → V → Prop}
variable {b q a : ℕ}

theorem triangular_volume (f w : V → ℕ) (Z : Matrix V V ℝ) (hd : ∀ i, Z i i = 2^w i)
    (hl : ∀ i j, Z i j ≠ 0 → i = j ∨ f j < f i) : Z.det = 2^(∑ i, w i) := by
  rw [Matrix.det_apply', sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [hd, Finset.prod_pow_eq_pow_sum]
  intro σ _ hn
  have hex : ∃ i, Z (σ i) i = 0 := by
    by_contra! h
    have hc (i : V) (_ : i ∈ univ) : f i ≤ f (σ i) := by
      rcases hl _ _ (h i) with he|he
      · rw [he]
      · exact he.le
    have hh := (sum_eq_sum_iff_of_le hc).mp (Equiv.sum_comp σ f).symm
    apply hn
    ext i
    exact ((hl _ _ (h i)).resolve_right (not_lt_of_ge (hh i (mem_univ _)).ge))
  obtain ⟨i, hi⟩ := hex
  rw [prod_eq_zero (f := fun j => Z (σ j) j) (mem_univ i) hi, mul_zero]

theorem wrap_scale {x u : ℝ} {l r : ℕ} (h : Read (2^q) x u) (hg : a+r ≤ q+l) :
    Read (2^a) (2^l * x / 2^r) (2^l * u / 2^r) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hg
  refine ⟨(2 : ℤ)^s * k, ?_⟩
  push_cast at hk ⊢
  rw [← sub_div, ← mul_sub, hk, ← mul_assoc, ← pow_add, Nat.add_comm l q, hs,
    pow_add, pow_add]
  field_simp

theorem read_grid {x u : ℝ} (h : Read (2^a) x u) (hu : OnGrid 1 u) : OnGrid 1 x := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,hj⟩ := hu
  refine ⟨j - (2:ℤ)^a * k, ?_⟩
  push_cast at hk hj ⊢
  linarith


/-- Non-uniform diagonal costs. The functions need not be injective. -/
theorem capacity {X : Matrix V V ℝ} (h : Fits b q H X)
    (f l r w : V → ℕ) (hd : ∀ i, l i = r i + w i)
    (hu : ∀ i j, H i j → a+r j ≤ q+l i)
    (hl : ∀ i j, ¬ H i j → f j < f i ∧ r j + b ≤ l i) :
    a * (Fintype.card V - X.rank) ≤ ∑ i, w i := by
  classical
  let L : Matrix V V ℝ := diagonal fun i => 2^l i
  let R : Matrix V V ℝ := diagonal fun i => (2^r i)⁻¹
  let A := L * X * R
  let Z : Matrix V V ℝ := Matrix.of fun i j =>
    if H i j then (if i = j then 2^w i else 0) else A i j
  have hr : A.rank ≤ X.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have he (i j) : A i j = 2^l i * X i j / 2^r j := by
    simp only [A,L,R,mul_diagonal,diagonal_mul,div_eq_mul_inv]
  have hpres (i j) (hij : H i j) : Read (2^a) (A i j) (Z i j) := by
    rw [he]
    have hv := wrap_scale ((h i j).2 hij) (hu i j hij)
    have hi : Z i j = 2^l i * (1 : Matrix V V ℝ) i j / 2^r j := by
      by_cases eq : i = j
      · subst j
        simp [Z, hij, hd i, pow_add]
      · simp [Z, hij, eq]
    rw [hi]
    exact hv
  have hreg : Register 1 (2^a) A Z := by
    constructor
    · intro i j
      by_cases hij : H i j
      · apply read_grid (hpres i j hij)
        refine ⟨if i = j then (2:ℤ)^w i else 0, by simp [Z,hij]⟩
      · obtain ⟨z,hz⟩ := grid_scale (h i j).1 (hl i j hij).2
        exact ⟨z,by simpa [he] using hz⟩
    · intro i j
      by_cases hij : H i j
      · exact hpres i j hij
      · exact ⟨0,by simp [Z,hij]⟩
  have hdet : Z.det = 2^(∑ i, w i) := by
    apply triangular_volume f
    · intro i
      have hii : H i i := by
        by_contra hn
        exact lt_irrefl _ (hl i i hn).1
      simp [Z,hii]
    · intro i j hn
      by_cases hij : H i j
      · by_cases heq : i = j
        · exact Or.inl heq
        · exact (hn (by simp [Z,hij,heq])).elim
      · exact Or.inr (hl i j hij).1
  have hv := readout_volume (by norm_num) hreg (by rw [hdet]; positivity)
  rw [hdet, abs_of_pos (by positivity)] at hv
  push_cast at hv
  rw [one_pow, one_mul, one_mul, ← pow_mul] at hv
  exact (Nat.mul_le_mul_left a (Nat.sub_le_sub_left hr _)).trans
    ((pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hv)


/-- Each missed interval pays b bits. A specified position must retain
a bits of wrap after the shifts. -/
theorem cut_capacity {X : Matrix V V ℝ} (h : Fits b q H X)
    (f p : V → ℕ) (miss : Finset V) (t : ℕ) (ha : a + b*t ≤ q+b)
    (hp : ∀ i, p i + (if i ∈ miss then 0 else 1) ≤ t)
    (hh : ∀ i j, ¬ H i j → f j < f i ∧
      p j + (if j ∈ miss then 0 else 1) ≤ p i) :
    a * (Fintype.card V - X.rank) ≤ b * miss.card := by
  let l (i : V) := b * p i + b
  let r (i : V) := b * (p i + if i ∈ miss then 0 else 1)
  let w (i : V) := if i ∈ miss then b else 0
  have hd (i) : l i = r i + w i := by
    by_cases hi : i ∈ miss <;> simp [l,r,w,hi,Nat.mul_add]
  have hu (i j) (_ : H i j) : a + r j ≤ q + l i := by
    have hc : r j ≤ b*t := Nat.mul_le_mul_left b (hp j)
    unfold l
    omega
  have hl (i j) (he : ¬ H i j) : f j < f i ∧ r j + b ≤ l i :=
    ⟨(hh i j he).1, Nat.add_le_add_right (Nat.mul_le_mul_left b (hh i j he).2) _⟩
  have hc := capacity h f l r w hd hu hl
  simpa [w, Nat.mul_comm] using hc

/-- Concrete cuts on a line. Each pair represents an inclusive interval. -/
theorem interval_capacity {X : Matrix V V ℝ} (h : Fits b q H X)
    (start finish : V → ℕ) (hs : ∀ i, start i ≤ finish i)
    (hh : ∀ i j, ¬ H i j → finish j < start i)
    (T : Finset ℕ) (ha : a + b*T.card ≤ q+b) :
    a * (Fintype.card V - X.rank) ≤
      b * #{i | ¬ ∃ t ∈ T, start i ≤ t ∧ t ≤ finish i} := by
  let left (i : V) := T.filter fun t => t < start i
  let right (i : V) := T.filter fun t => t ≤ finish i
  let miss := univ.filter fun i => ¬ ∃ t ∈ T, start i ≤ t ∧ t ≤ finish i
  have hp (i) : (left i).card + (if i ∈ miss then 0 else 1) ≤ (right i).card := by
    have hsub : left i ⊆ right i := by
      intro t ht
      obtain ⟨ht,hlt⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨ht, hlt.le.trans (hs i)⟩
    split
    next => exact card_le_card hsub
    next hn =>
      have he : ∃ t ∈ T, start i ≤ t ∧ t ≤ finish i := by
        by_contra he
        exact hn (mem_filter.mpr ⟨mem_univ _,he⟩)
      obtain ⟨t,ht,h1,h2⟩ := he
      apply card_lt_card
      exact ⟨hsub,fun H => (not_lt_of_ge h1)
        (mem_filter.mp (H (mem_filter.mpr ⟨ht,h2⟩))).2⟩
  apply cut_capacity h start (fun i => (left i).card) miss T.card ha
  · exact fun i => (hp i).trans (card_le_card (filter_subset _ _))
  · intro i j hn
    have hc := hh i j hn
    refine ⟨lt_of_le_of_lt (hs j) hc, (hp j).trans (card_le_card ?_)⟩
    intro t ht
    obtain ⟨ht,hlt⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht, lt_of_le_of_lt hlt hc⟩

end TensorCuts.Masked

end
