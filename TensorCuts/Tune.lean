module

public import TensorCuts.Energy

/-!
# Integer parameters for correlation amplification

a, b and v denote mean diagonal score, mean squared diagonal score
and mean off-diagonal energy per query. The integer choices use only
multiplication and addition on the original modular scores.
-/

@[expose] public section

namespace TensorCuts.Weighted

theorem round_up (x : ℝ) (hx : 0 ≤ x) :
    ∃ n : ℕ, 0 < n ∧ x < n ∧ (n:ℝ) ≤ x+1 := by
  refine ⟨⌊x⌋₊+1, Nat.succ_pos _,?_,?_⟩
  · rw [Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  · rw [Nat.cast_add_one]
    linarith only [Nat.floor_le hx]

theorem choose_parameters {a b v : ℝ}
    (ha : 0 < a) (hs : a^2 ≤ b) (hb : b ≤ a) (hv : 0 ≤ v) :
    ∃ c r k : ℕ, 0 < c ∧ 0 < r ∧ 0 < k ∧
      c*b ≤ a ∧ a ≤ 2*c*b ∧ 1/2 ≤ r*(c:ℝ)*a ∧ ((r:ℝ)-1)*c*a ≤ 1/2 ∧
      4*v ≤ k*b ∧ (r:ℝ)*k*a^2 ≤ 12*(b+v) := by
  have hp : 0 < b := (sq_pos_of_pos ha).trans_le hs
  let c := ⌊a/b⌋₊
  have hc : 0 < c := Nat.floor_pos.mpr ((one_le_div hp).mpr hb)
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have h1 : c*b ≤ a := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ha.le hp.le))
  have h2 : a ≤ 2*c*b := by
    have h : a/b < (c:ℝ)+1 := Nat.lt_floor_add_one _
    exact (div_le_iff₀ hp).mp (by linarith)
  have hz : 0 < 2*(c:ℝ)*a := by positivity
  obtain ⟨r,hr,hr1,hr2⟩ := round_up (1/(2*c*a)) (by positivity)
  obtain ⟨k,hk,hk1,hk2⟩ := round_up (4*v/b) (by positivity)
  have h3 : 1/2 ≤ r*(c:ℝ)*a := by linarith only [(div_lt_iff₀ hz).mp hr1]
  have h4 : ((r:ℝ)-1)*c*a ≤ 1/2 := by
    have h : (r:ℝ)-1 ≤ 1/(2*c*a) := by linarith
    linarith only [(le_div_iff₀ hz).mp h]
  have h5 : 4*v ≤ k*b := ((div_lt_iff₀ hp).mp hk1).le
  have h6 : (k:ℝ)*b ≤ 4*(b+v) := by
    have h : (k:ℝ)-1 ≤ 4*v/b := by linarith
    linarith only [(le_div_iff₀ hp).mp h,hp]
  refine ⟨c,r,k,hc,hr,hk,h1,h2,h3,h4,h5,?_⟩
  have h7 : (c:ℝ)*a ≤ 1 := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [h1,mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ c by positivity)]
  have h8 : r*(c:ℝ)*a ≤ 3/2 := by linarith only [h4,h7]
  have h9 : r*a^2 ≤ 3*b := by
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (r:ℝ)*a by positivity),
      mul_le_mul_of_nonneg_right h8 hp.le]
  linarith only [mul_le_mul_of_nonneg_right h9 (show (0:ℝ) ≤ k by positivity),h6]

theorem amplified_energy {a b N P : ℝ} {r c : ℕ}
    (hN : 0 < N) (ha : 0 < a) (hc : (c:ℝ)*b ≤ a)
    (hr1 : 1/2 ≤ (r:ℝ)*c*a) (hr2 : ((r:ℝ)-1)*c*a ≤ 1/2)
    (he : P ≤ (r:ℝ)*(N*(5*b/4)) + r*((r:ℝ)-1)*(N*a^2)) :
    8*(N - 2*c*(r*(N*a)) + (c:ℝ)^2*P) ≤ 7*N := by
  have h0 : 0 ≤ (r:ℝ)*c*a*N :=
    mul_nonneg (mul_nonneg (by positivity) ha.le) hN.le
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (c:ℝ)),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ (r:ℝ)*c*N by positivity),
    mul_le_mul_of_nonneg_left hr2 h0,
    mul_le_mul_of_nonneg_right hr1 hN.le]

end TensorCuts.Weighted
