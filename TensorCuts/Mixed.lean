module

public import TensorCuts.ShiftCount

/-!
# Exact all-field capacity for mixed right shifts

The forward candidate is a static threshold. For a competing
moving threshold, count the steps whose crossing count reaches
the smaller endpoint width. Many such steps saturate one of
the input/output bounds. Otherwise the uncompensated total loss
is at most the distance travelled by the threshold.
-/

@[expose] public section

namespace TensorCuts.Routing

/-- A certificate for a path of cuts starting at i, finishing at j
and paying r bits on the shifts. At a comparison height K, at most
M steps need a loss allowance of D-K. -/
def Charges (l t i j r g : ℕ) : Prop :=
  ∀ K, K ≤ j → K+i ≤ l+t → ∀ D, D = l ∨ D = t →
    ∃ M : ℕ, M*K ≤ r ∧ g ≤ r + M*(D-K) + (i-j)

private theorem charge_step {l t i j k r g : ℕ} (d : ℕ)
    (jk : j ≤ k) (ki : k ≤ i) (old : Charges l t k j r g) :
    Charges l t i j (toll (l+t) d i k + r) (gain (l+t) t d + g) := by
  intro K hk hi D hd
  obtain ⟨M, cap, loss⟩ := old K hk (by omega) D hd
  by_cases big : K ≤ toll (l+t) d i k
  · have bound : gain (l+t) t d ≤ D := by unfold gain; omega
    refine ⟨M+1, ?_, ?_⟩ <;> rw [Nat.succ_mul] <;> omega
  · have bound : gain (l+t) t d ≤ toll (l+t) d i k + (i-k) := by
      unfold gain
      unfold toll at *
      omega
    exact ⟨M, by omega, by omega⟩

theorem scan_certificate (l t : ℕ) (ds : List ℕ) (v : ℕ → ℕ) {j : ℕ}
    (jb : j ≤ l+t) :
    ∃ i r, j ≤ i ∧ i ≤ l+t ∧ v i + r ≤ scan (l+t) ds v j ∧
      Charges l t i j r (ds.map (gain (l+t) t)).sum := by
  induction ds generalizing v with
  | nil =>
    refine ⟨j, 0, le_rfl, jb, le_rfl, ?_⟩
    intro K _ _ D _
    exact ⟨0, by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨k, r, jk, kb, expense, old⟩ := ih ((shift (l+t) d).foldl step v)
    obtain ⟨i, ki, ib, back⟩ := block_lower v kb (shift_ok (l+t) d)
    rw [shift_cross] at back
    refine ⟨i, toll (l+t) d i k + r, jk.trans ki, ib, ?_, ?_⟩
    · rw [scan_cons]
      omega
    · rw [List.map_cons, List.sum_cons]
      exact charge_step d jk ki old


private theorem endpoints {n m i j l t : ℕ} (mn : m ≤ n) (ji : j ≤ i) :
    m*t + m*(l-j) + (n-m)*(i-l) ≤ n*(i-l) + m*(l+t-j) := by
  have one := Nat.mul_le_mul_left m (show t + (l-j) ≤ i-l + (l+t-j) by omega)
  have two : m*(i-l) + (n-m)*(i-l) = n*(i-l) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le mn]
  rw [Nat.mul_add, Nat.mul_add] at one
  omega

private theorem cost_lower {n m i j l t r g : ℕ} (ji : j ≤ i) (ib : i ≤ l+t)
    (bill : Charges l t i j r g) :
    min (min (n*t) (m*(l+t))) (m*t + g) ≤ n*(i-l) + r + m*(l+t-j) := by
  by_cases more : n ≤ m
  · have one := Nat.mul_le_mul_left n (show t ≤ i-l + (l+t-j) by omega)
    rw [Nat.mul_add] at one
    have := Nat.mul_le_mul_right (l+t-j) more
    omega
  have ep := endpoints (n := n) (m := m) (t := t) (l := l) (by omega) ji
  by_cases left : j + i ≤ l+t
  · obtain ⟨M, cap, loss⟩ := bill j le_rfl left l (Or.inl rfl)
    by_cases full : m ≤ M
    · have paid := (Nat.mul_le_mul_right j full).trans cap
      have eq : m*j + m*(l+t-j) = m*(l+t) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
      omega
    · have small := Nat.mul_le_mul_right (l-j) (show M+1 ≤ m by omega)
      rw [Nat.succ_mul] at small
      have other := Nat.mul_le_mul_right (i-l) (show 1 ≤ n-m by omega)
      rw [Nat.one_mul] at other
      omega
  · obtain ⟨M, cap, loss⟩ := bill (l+t-i) (by omega) (by omega) t (Or.inr rfl)
    by_cases full : n-m ≤ M
    · have paid := (Nat.mul_le_mul_right (l+t-i) full).trans cap
      have one := Nat.mul_le_mul_left (n-m) (show t ≤ i-l + (l+t-i) by omega)
      rw [Nat.mul_add] at one
      have eq : m*t + (n-m)*t = n*t := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
      omega
    · have small := Nat.mul_le_mul_right (i-l) (show M+1 ≤ n-m by omega)
      rw [Nat.succ_mul] at small
      rw [show t-(l+t-i) = i-l by omega] at loss
      by_cases hm : m = 0
      · subst m
        simp
      have other := Nat.mul_le_mul_right (l-j) (show 1 ≤ m by omega)
      rw [Nat.one_mul] at other
      omega

theorem retained_lower (l t n m : ℕ) (ds : List ℕ) :
    budget l t n m ds ≤ retained l t n m ds := by
  rw [read_last]
  let v := profile (fields l n t)
  obtain ⟨j, _, jb, store⟩ := block_lower (scan (l+t) ds v) (Nat.zero_le (l+t))
    (store_ok (l+t) m)
  rw [store_cross] at store
  obtain ⟨i, r, ji, ib, shifts, bill⟩ := scan_certificate l t ds v jb
  unfold v at shifts
  rw [field_count, min_eq_right (by omega)] at shifts
  have combined := (Nat.add_le_add_right shifts (m*(l+t-j))).trans store
  exact (cost_lower (n := n) (m := m) ji ib bill).trans combined

/-- The optimum depends on the shift distances only through a sum
of effective widths. This includes zero-width fields and empty schedules. -/
theorem mixed_capacity (l t n m : ℕ) (ds : List ℕ) :
    retained l t n m ds =
      min (min (n*t) (m*(l+t))) (m*t + (ds.map (gain (l+t) t)).sum) :=
  le_antisymm (retained_upper l t n m ds) (retained_lower l t n m ds)

end TensorCuts.Routing

end
