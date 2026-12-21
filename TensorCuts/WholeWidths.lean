module

public import TensorCuts.ThreeBanks

/-!
# Whole product counts for every sufficiently large alphabet

The finite answer uses powers of naturals to avoid rounding real
exponents. The only mathematical premise of the last theorem is
ShiftedLaw, the strict-slack form of the integral crossing theorem.
-/

@[expose] public section

namespace TensorCuts.Recross

open Finset

set_option exponentiation.threshold 30000
variable {K d : ℕ}

def point (x : Fin 6 → Fin d) : Assignment :=
  fun i => if h : i < 6 then ((x ⟨i,h⟩).val,0) else (0,0)

def target (x : Fin 6 → Fin d) : ℤ :=
  (if x 0 = x 1 then 1 else 0) * ((if x 2 = x 3 then 1 else 0) *
    (if x 4 = x 5 then 1 else 0))

theorem exact_line (hd : d ≤ K^10000) (x : Fin 6 → Fin d) (i j : Fin 6) :
    initial K i.val j.val (clip (point x)) = if x i = x j then 1 else 0 := by
  have h (i : Fin 6) : (clip (point x) i.val).1 = (Fin.castLE hd (x i)).val := by
    simp [clip,point,i.isLt]
  simp only [initial,h,Fin.val_eq_val,ite_mul,one_mul,zero_mul]
  rw [Fintype.sum_ite_eq]
  simp [eq_comm]

theorem exact_table (hd : d ≤ K^10000) (x : Fin 6 → Fin d) :
    exposeSix (lookup K) (point x) = target x := by
  unfold exposeSix lookup
  simp only [Pi.mul_apply, mul_one]
  exact congrArg₂ (· * ·) (exact_line hd x 0 1)
    (congrArg₂ (· * ·) (exact_line hd x 2 3) (exact_line hd x 4 5))

theorem choose_base (M m : ℕ) (hM : 0 < M) (hm : m ≠ 0) (hd : M^m < d) :
    ∃ k : ℕ, M < k ∧ d ≤ k^m ∧ k^m ≤ d * 2^m := by
  have he : ∃ t : ℕ, d ≤ t^m := ⟨d,Nat.le_self_pow hm d⟩
  let k := Nat.find he
  have hh : d ≤ k^m := Nat.find_spec he
  have hk : M < k := by
    by_contra! hn
    exact hd.not_ge (hh.trans (Nat.pow_le_pow_left hn m))
  have hs : ¬d ≤ (k-1)^m := Nat.find_min he (show k - 1 < k by omega)

  refine ⟨k,hk,hh,?_⟩
  calc
    _ ≤ ((k-1)*2)^m := Nat.pow_le_pow_left (by omega) m
    _ = (k-1)^m * 2^m := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (le_of_not_ge hs)

def Bound (m d r s : ℕ) (f : Score) : Prop :=
  ∃ w, w^r ≤ d^s ∧ Separated m w f

theorem absorb {r s a t m u : ℕ} {f : Score} (hu : 0 < u) (hk : t*u^3 ≤ K)
    (hd : K^10000 ≤ d*u) (hs : s ≤ 3*r) (ha : (a+1)*r = 10000*s)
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
    _ = (K^10000)^s := by rw [← pow_mul,ha,pow_mul]
    _ ≤ (d*u)^s := Nat.pow_le_pow_left hd s
    _ = _ := mul_pow _ _ _

def Retrieved (d : ℕ) : Prop :=
  ∃ A B C : Score, Bound 42 d 5 13 A ∧ Bound 26 d 200 341 B ∧
    Bound 38 d 5 7 C ∧ ∀ x : Fin 6 → Fin d,
      A (point x) + B (point x) + C (point x) = target x

theorem retrieval_at (u : ℕ) (hu : 0 < u) (hk : 3*u^3 ≤ K)
    (hd : d ≤ K^10000) (hs : K^10000 ≤ d*u)
    (supply : Supply K seed examplePlan) : Retrieved d := by
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hk
  have hk' : 2*u^3 ≤ K := le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) hk
  obtain ⟨A,B,C,hA,hB,hC,h⟩ := assembled hK supply
  exact ⟨A,B,C,absorb (a := 25999) hu hk hs (by decide) (by decide) hA,
    absorb (a := 17049) hu hk' hs (by decide) (by decide) hB,
    absorb (a := 13999) hu hk' hs (by decide) (by decide) hC,
    fun x => (congrFun h.symm (point x)).trans (exact_table hd x)⟩

theorem all_large (law : ShiftedLaw) : ∃ D : ℕ, ∀ d > D, Retrieved d := by
  obtain ⟨M,hM⟩ := eventually_supplied law seven_leaves
  let u : ℕ := 2^10000
  let L := max M (3*u^3)
  refine ⟨L^10000,?_⟩
  intro d hd
  obtain ⟨k,hk,hd,hb⟩ := choose_base L 10000 (by unfold L u; positivity) (by decide) hd
  have ⟨h₁,h₂⟩ := max_le_iff.mp hk.le
  exact retrieval_at u (Nat.pow_pos (by decide)) h₂ hd hb (hM _ h₁)

end TensorCuts.Recross
