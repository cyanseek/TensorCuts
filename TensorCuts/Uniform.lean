module

public import TensorCuts.PowerTail
public import TensorCuts.Components

/-!
# Agreement with equiprobable public signals

A real-valued converse for arbitrary asymmetric local samplers.
Integral parts of different label masses may compete for signal
values. The argument accounts for that competition without assuming
that integral parts initially occupy deterministic rows.
-/
@[expose] public section

namespace TensorCuts.Signals
open Finset

variable {A H J : Type} [Fintype A] [Fintype H] [Fintype J]

/-- Every public state is used with the same probability. -/
def Equiprobable (P : Policy A H J) : Prop :=
  ∀ h, (Fintype.card H : ℝ) * P.weight h = 1

/-- Include the first agent as one more factor when applying AM–GM. -/
def allAgents (P : Policy A H J) : Policy A H (Option J) where
  weight := P.weight
  first := P.first
  rest h j := match j with
    | none => P.first h
    | some j => P.rest h j

omit [Fintype J] in
theorem allAgents_valid {P : Policy A H J} {p : A → ℝ}
    (v : Valid P p) : Valid (allAgents P) p := by
  refine ⟨v.signal, v.firstLaw, ?_, v.firstMarginal, ?_⟩
  · intro h j
    cases j with
    | none => exact v.firstLaw h
    | some j => exact v.restLaw h j
  · intro j i
    cases j with
    | none => exact v.firstMarginal i
    | some j => exact v.restMarginal j i

noncomputable def symLaw (P : Policy A H J) (h : H) : A → ℝ :=
  average (allAgents P) h

theorem symLaw_law {P : Policy A H J} {p : A → ℝ} (v : Valid P p) (h : H) :
    Law (symLaw P h) :=
  average_law (allAgents_valid v) h

theorem symLaw_total {P : Policy A H J} {p : A → ℝ}
    (v : Valid P p) (w : Equiprobable P) (i : A) :
    ∑ h, symLaw P h i = Fintype.card H * p i := by
  have val := allAgents_valid v
  have col (j : Option J) :
      ∑ h, (allAgents P).rest h j i = (Fintype.card H : ℝ) * p i := by
    rw [← val.restMarginal j i, mul_sum]
    apply sum_congr rfl
    intro h _
    rw [← mul_assoc, show (Fintype.card H : ℝ) * (allAgents P).weight h = 1 from w h, one_mul]
  unfold symLaw average
  rw [← sum_div, sum_comm]
  simp_rw [col]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem symLaw_dominates {P : Policy A H J} {p : A → ℝ}
    (v : Valid P p) (w : Equiprobable P) (i : A) :
    Fintype.card H * diagonal P i ≤ ∑ h, (symLaw P h i)^(Fintype.card J+1) := by
  unfold diagonal
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  have bd := product_bound (allAgents_valid v) h i
  rw [Fintype.prod_option, Fintype.card_option] at bd
  rw [← mul_assoc, ← mul_assoc, w h, one_mul]
  exact bd

variable [DecidableEq H]

omit [Fintype H] in
/-- Row subsets selected by each label have enough aggregate capacity
for the selected mass of any family of labels. -/
theorem selected_mass {u : H → A → ℝ} (law : ∀ h, Law (u h))
    (T : A → Finset H) (U : Finset A) :
    ∑ i ∈ U, ∑ h ∈ T i, u h i ≤ ((U.biUnion T).card : ℝ) := by
  calc
    _ ≤ ∑ i ∈ U, ∑ h ∈ U.biUnion T, u h i := by
      apply sum_le_sum
      intro i hi
      exact sum_le_sum_of_subset_of_nonneg (fun h hh => mem_biUnion.mpr ⟨i, hi, hh⟩)
        (fun h _ _ => (law h).1 i)
    _ = ∑ h ∈ U.biUnion T, ∑ i ∈ U, u h i := sum_comm
    _ ≤ ∑ _ ∈ U.biUnion T, (1 : ℝ) := sum_le_sum fun h _ =>
      (sum_le_univ_sum_of_nonneg (law h).1).trans_eq (law h).2
    _ = _ := by simp


variable [Nonempty J]

/-- Simultaneous per-label thresholds imply a packing of the residual
demands. Strictly better agreement on a label forces a strict increase
in its packed demand. -/
theorem equiprobable_packing {P : Policy A H J} {p a b : A → ℝ} {s : A → ℕ}
    (v : Valid P p) (w : Equiprobable P)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i)
    (total : ∀ i, Fintype.card H * p i = (s i : ℝ) + a i + b i)
    (score : ∀ i, (s i : ℝ) + (a i)^(Fintype.card J+1) + (b i)^(Fintype.card J+1)
      ≤ Fintype.card H * diagonal P i) :
    ∃ (k : ℕ) (f : A → ℕ) (c : A → ℝ), k + ∑ i, s i ≤ Fintype.card H ∧
      Packs univ c f k ∧ (∀ i, a i ≤ c i) ∧
      ∀ i, (s i : ℝ) + (a i)^(Fintype.card J+1) + (b i)^(Fintype.card J+1)
        < Fintype.card H * diagonal P i → a i < c i := by
  have law := symLaw_law v
  have cap (i : A) (h : H) : symLaw P h i ≤ 1 :=
    (single_le_sum (f := symLaw P h) (fun j _ => (law h).1 j) (mem_univ i)).trans_eq (law h).2
  choose T sizes weak strict using fun i =>
    concentrated_rows (u := fun h => symLaw P h i) (fun h => (law h).1 i)
      (cap i) (ha i) (hb i) (Fintype.card_pos (α := J)) ((symLaw_total v w i).trans (total i))
  let c (i : A) := (∑ h ∈ T i, symLaw P h i) - s i
  have lo (i : A) : a i ≤ c i := by
    have hh := weak i ((score i).trans (symLaw_dominates v w i))
    exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact hh)
  have capacity (U : Finset A) :
      ((∑ i ∈ U, s i : ℕ) : ℝ) + ∑ i ∈ U, c i ≤ ((U.biUnion T).card : ℝ) := by
    simp only [c, sum_sub_distrib, Nat.cast_sum]
    linarith only [selected_mass law T U]
  obtain ⟨k, f, count, bins⟩ :=
    packing_of_selections sizes (fun i => (ha i).trans_le (lo i)) capacity univ
  refine ⟨k, f, c, count.trans (card_le_univ _), bins, lo, ?_⟩
  intro i better
  have hh := strict i (better.trans_le (symLaw_dominates v w i))
  exact lt_sub_iff_add_lt.mpr (by rw [add_comm]; exact hh)


/-- A group cannot contain K labels each strictly larger than 1/K. -/
private theorem count_packed {k K : ℕ} {f : A → ℕ} {c : A → ℝ} (hk : 0 < K)
    (bins : Packs univ c f k) (strict : ∀ i, 1/(K : ℝ) < c i) :
    Fintype.card A ≤ k * (K-1) := by
  have hk' : (0 : ℝ) < K := Nat.cast_pos.mpr hk
  let group (j : ℕ) := univ.filter fun i => f i = j
  have short (j : ℕ) : (group j).card ≤ K - 1 := by
    by_contra! bad
    have leak : K ≤ (group j).card := by omega
    have nonempty := card_pos.mp (hk.trans_le leak)
    have s : ∑ i ∈ group j, c i ≤ 1 := by
      unfold group
      rw [sum_filter]
      exact bins.2 j
    have t : (1 : ℝ) ≤ ∑ _i ∈ group j, 1/(K : ℝ) := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, le_div_iff₀ hk', one_mul]
      exact_mod_cast leak
    exact (t.trans_lt (sum_lt_sum_of_nonempty nonempty (fun i _ => strict i))).not_ge s
  have card : ∑ j ∈ range k, (group j).card = Fintype.card A := by
    have covered (i : A) : f i ∈ range k := mem_range.mpr (bins.1 i (mem_univ _))
    have count (j : ℕ) : (group j).card = ∑ i, (if f i = j then (1 : ℕ) else 0) := by
      rw [← sum_filter]
      simp [group]
    simp_rw [count]
    rw [sum_comm]
    simp [covered]
  calc
    _ = ∑ j ∈ range k, (group j).card := card.symm
    _ ≤ ∑ _j ∈ range k, (K-1) := sum_le_sum fun j _ => short j
    _ = _ := by simp

/-- Uniform-label converse. Put r = n*s + m and K = ceil(n/m)
for m>0. Each column has mass s + 1/K + b = r/n. At least one
diagonal entry is no larger than the sharp power-sum threshold. -/
theorem uniform_upper {P : Policy A H J} {p : A → ℝ} {s m K : ℕ} {b : ℝ}
    (v : Valid P p) (w : Equiprobable P)
    (budget : Fintype.card H = Fintype.card A * s + m) (hk : 0 < K)
    (tight : m * (K-1) < Fintype.card A) (hb : 0 ≤ b)
    (total : ∀ i, Fintype.card H * p i = (s : ℝ) + 1/(K : ℝ) + b) :
    ∃ i, Fintype.card H * diagonal P i ≤
      (s : ℝ) + (1/(K : ℝ))^(Fintype.card J+1) + b^(Fintype.card J+1) := by
  by_contra! high
  have pos : (0 : ℝ) < 1/(K : ℝ) := by positivity
  obtain ⟨k, f, c, count, bins, _, better⟩ := equiprobable_packing
    (s := fun _ => s) (a := fun _ => 1/(K : ℝ)) (b := fun _ => b)
    v w (fun _ => pos) (fun _ => hb) total (fun i => (high i).le)
  simp only [sum_const, card_univ, smul_eq_mul] at count
  have le : k ≤ m := by omega
  exact tight.not_ge ((count_packed hk bins (fun i => better i (high i))).trans
    (Nat.mul_le_mul_right _ le))

end TensorCuts.Signals

end
