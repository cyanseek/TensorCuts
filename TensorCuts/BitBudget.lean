module

public import TensorCuts.BankCompiler

/-!
# Integer bit budgets for the two sufficient side conditions

The cost can be paid by bounding either the entries or a common
denominator independently for each bank.
-/

@[expose] public section

namespace TensorCuts.BankBits

open Matrix Finset TensorCuts.MatrixBound

variable {I J S Z : Type} [Fintype I] [Fintype J] {q t b : ℕ}

def Budget (A : Matrix I J ℝ) (b : ℕ) : Prop :=
  (∀ i j, |A i j| ≤ (2:ℝ)^b) ∨
  (∃ D : ℕ, 0 < D ∧ D ≤ 2^b ∧ ∀ i j, ∃ z : ℤ, (D:ℝ)*A i j = z)

def length (t b : ℕ) := 4 + b/t

theorem enough_bits (hq : 0 < q) (ht : q ≤ t) (b : ℕ) :
    t + (b + q*2) < t * length t b := by
  have h1 := Nat.mod_add_div b t
  have h2 := Nat.mod_lt b (hq.trans_le ht)
  unfold length
  rw [Nat.mul_add]
  omega

omit [Fintype I] [Fintype J] in
theorem ready_bits {A : Matrix I J ℝ} (h : Budget A b) (hq : 0 < q) (ht : q ≤ t) :
    Ready A (2^q) (2^t) (length t b) := by
  have hh : (2:ℝ)^t * (2^b * (2^q)^2) < ((2:ℝ)^t)^length t b := by
    rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
    exact pow_lt_pow_right₀ (by norm_num) (enough_bits hq ht b)
  rcases h with ha|⟨D,hd,hD,hg⟩
  · left
    refine ⟨2^b,ha,?_⟩
    push_cast
    have h₂ : (1:ℝ) ≤ (2^q)^2 :=
      one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) h₂) (by positivity)) hh
  · right
    refine ⟨D,hd,hg,?_⟩
    push_cast
    have h₂ : (D:ℝ) ≤ 2^b := by exact_mod_cast hD
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity)) hh

variable [Fintype S]

theorem low_bits {A : S → Matrix I J ℝ} {B : S → ℕ}
    (hq : 0 < q) (ht : q ≤ t) (h : ∀ s, Budget (A s) (B s))
    (L : S → Z → I) (R : S → Z → J) (U : Z → ℝ)
    (lift : ∀ z, ∃ w : ℤ, U z = raw A L R z + (2:ℝ)^q*w) :
    ∃ (X : S → Matrix I J ℤ) (V : Z → ℝ),
      (∀ s, (realM (X s)).rank ≤ (A s).rank * (4+B s/t)) ∧
      (∀ z, ∃ w : ℤ, V z = (small X L R z:ℝ)/(2:ℝ)^(2*t) + (2:ℝ)^q*w) ∧
      ∀ z, |U z - V z| ≤
        (∑ s, ((A s).rank:ℝ)*((5:ℝ)+((B s/t:ℕ):ℝ)))/(2:ℝ)^t := by
  have hl : ∀ z, ∃ w : ℤ, U z = raw A L R z + ((2^q:ℕ):ℝ)*w := by
    simpa using lift
  obtain ⟨X,V,hx,hv,he⟩ := compile_banks (N := fun s => length t (B s))
    (by positivity) (by positivity) (fun s => ready_bits (h s) hq ht) L R U hl
  refine ⟨X,V,hx,?_,?_⟩
  · intro z
    obtain ⟨w,hw⟩ := hv z
    refine ⟨w,?_⟩
    rw [mul_comm 2 t,pow_mul]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hw
  · intro z
    have hz := he z
    have add (i : ℕ) : ((length t i:ℕ):ℝ) + 1 = 5+((i/t:ℕ):ℝ) := by
      unfold length
      push_cast
      ring
    simpa only [add,Nat.cast_pow,Nat.cast_ofNat] using hz

omit [Fintype S] in
theorem discrepancy [Fintype Z] (U V : Z → ℝ) {e : ℝ} (h : ∀ z, |U z - V z| ≤ e) :
    ∑ z, (U z - V z)^2 ≤ (Fintype.card Z:ℝ)*e^2 := by
  refine le_trans (sum_le_sum (fun z _ => ?_ : ∀ z ∈ univ, (U z - V z)^2 ≤ e^2)) ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h z) 2
  · simp

end TensorCuts.BankBits
