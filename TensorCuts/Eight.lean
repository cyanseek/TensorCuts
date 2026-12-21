module

public import TensorCuts.WholeWidths

/- Three-field equality on three banks with exponents (13/5, 1696307/1000000, 7/5).
   The hypothesis is the integral two-wire shifted-crossing law of the original proof. -/
@[expose] public section

namespace TensorCuts.Recross.Eight

set_option exponentiation.threshold 260000000

def start : Net :=
  ⟨6,[⟨0,1,100000000⟩,⟨2,3,100000000⟩,⟨4,5,100000000⟩]⟩

def route : Plan :=
  .fork 0 1 195415676 42575975
    (.fork 2 5 259999999 169630699 (.leaf 682) (.leaf 410))
    (.fork 2 5 139999999 63446258 (.leaf 678)
      (.fork 3 8 49506118 159999999
        (.fork 0 8 159999999 49506118 (.leaf 11882)
          (.fork 5 8 97424024 46742296 (.leaf 20134)
            (.fork 7 17 54848049 70618463 (.leaf 167590) (.leaf 107866))))
        (.leaf 1642)))

def caps : Limits := ⟨259999999,169630699,139999999⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem numeric : check caps start route = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem wire_layout : layout start route = true := by decide +kernel

variable {K d : ℕ}

theorem rescale (k : ℕ) : (k^10000)^10000 = k^100000000 := by
  rw [← pow_mul]

theorem large_edge (i j : ℕ) :
    EdgeForm K ⟨i,j,100000000⟩ (initial (K^10000) i j) := by
  have h : ∃ l r : Fin ((K^10000)^10000) → Value → ℤ,
      ∀ z, initial (K^10000) i j z = ∑ t, l t (z i) * r t (z j) :=
    initial_edge (K^10000) i j
  rw [rescale] at h
  exact h

theorem factors (hk : 0 < K) (h : Supply K start route) :
    Three K 3 2 3 caps (lookup (K^10000)) := by
  have net : Network K start.edges (lookup (K^10000)) :=
    .cons (large_edge 0 1) (.cons (large_edge 2 3) (.cons (large_edge 4 5) .nil))
  exact collect hk (realize numeric wire_layout h net)

def Exact (d : ℕ) : Prop :=
  ∃ A B C : Score, Bound 42 d 5 13 A ∧ Bound 26 d 1000000 1696307 B ∧
    Bound 38 d 5 7 C ∧ ∀ x : Fin 6 → Fin d,
      A (point x) + B (point x) + C (point x) = target x

theorem absorb_scaled {r s a t m u : ℕ} {f : Score} (hu : 0 < u) (hk : t*u^3 ≤ K)
    (hd : K^100000000 ≤ d*u) (hs : s ≤ 3*r) (ha : (a+1)*r = 100000000*s)
    (h : Limit m (t*K^a) f) : Bound m d r s f := by
  obtain ⟨w,hw,he⟩ := h
  have hm : w*u^3 ≤ K^(a+1) := by
    rw [pow_succ]
    calc
      _ ≤ t*K^a*u^3 := Nat.mul_le_mul_right _ hw
      _ = K^a*(t*u^3) := by rw [mul_comm t,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hk
  refine ⟨w,Nat.le_of_mul_le_mul_right (c := u^s) ?_ (pow_pos hu _),he⟩
  calc
    _ ≤ w^r * u^(3*r) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu hs)
    _ = (w*u^3)^r := by rw [mul_pow,← pow_mul]
    _ ≤ (K^(a+1))^r := Nat.pow_le_pow_left hm r
    _ = (K^100000000)^s := by rw [← pow_mul,ha,pow_mul]
    _ ≤ (d*u)^s := Nat.pow_le_pow_left hd s
    _ = _ := mul_pow _ _ _

theorem retrieve (u : ℕ) (hu : 0 < u) (hk : 3*u^3 ≤ K)
    (hd : d ≤ K^100000000) (hs : K^100000000 ≤ d*u)
    (supply : Supply K start route) : Exact d := by
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hk
  have hk' : 2*u^3 ≤ K := le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) hk
  obtain ⟨A,B,C,hA,hB,hC,h⟩ := factors hK supply
  have he : d ≤ (K^10000)^10000 := by rw [rescale]; exact hd
  exact ⟨A,B,C,absorb_scaled (a := 259999999) hu hk hs (by decide) (by decide) hA,
    absorb_scaled (a := 169630699) hu hk' hs (by decide) (by decide) hB,
    absorb_scaled (a := 139999999) hu hk hs (by decide) (by decide) hC,
    fun x => (congrFun h.symm (point x)).trans (exact_table he x)⟩

theorem from_bases (n : ℕ) (hn : n ≠ 0) (M : ℕ)
    (make : ∀ k ≥ M, ∀ u : ℕ, 0 < u → 3*u^3 ≤ k →
      ∀ d, d ≤ k^n → k^n ≤ d*u → Exact d) : ∃ D : ℕ, ∀ d > D, Exact d := by
  let u : ℕ := 2^n
  let L := max M (3*u^3)
  refine ⟨L^n,?_⟩
  intro d hd
  obtain ⟨k,hk,hd,hb⟩ := choose_base L n (by unfold L u; positivity) hn hd
  have ⟨h₁,h₂⟩ := max_le_iff.mp hk.le
  exact make k h₁ u (Nat.pow_pos (by decide)) h₂ d hd hb

theorem below_seventeen_tenths (law : ShiftedLaw) : ∃ D : ℕ, ∀ d > D, Exact d := by
  obtain ⟨M,hM⟩ := eventually_supplied law numeric
  refine from_bases 100000000 (by decide) M ?_
  intro k hk u hu hs d hd hb
  exact retrieve u hu hs hd hb (hM k hk)

end TensorCuts.Recross.Eight
