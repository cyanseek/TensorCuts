module

public import TensorCuts.RandomAccess
public import Mathlib.Data.Int.ModEq

/-!
# Integer polynomial memory, restricted to a high-word slice

Fix the low part a of each input and vary independent high words.
When the common stride L is divisible by the high-word alphabet size Q,
quadratic variation vanishes modulo L*Q. This applies at every depth of a
fixed addition and multiplication circuit.
-/
@[expose] public section

namespace TensorCuts.Retrieval

/-- Arithmetic expressions with signed constants and no data-dependent branches. -/
inductive Expr (I : Type) where
  | const (n : ℤ)
  | input (i : I)
  | add (e f : Expr I)
  | mul (e f : Expr I)

variable {I K : Type}

def Expr.eval (a : I → ℤ) : Expr I → ℤ
  | .const n => n
  | .input i => a i
  | .add e f => e.eval a + f.eval a
  | .mul e f => e.eval a * f.eval a

/-- Linear part of the polynomial on this slice. -/
def Expr.linear (t : ℕ) (a : I → ℤ) : Expr I → ((I → Word t) →ₗ[Word t] Word t)
  | .const _ => 0
  | .input i => LinearMap.proj i
  | .add e f => e.linear t a + f.linear t a
  | .mul e f => (e.eval a : Word t) • f.linear t a + (f.eval a : Word t) • e.linear t a

variable {t : ℕ}

def value (a : I → ℤ) (L : ℤ) (x : I → Word t) (i : I) : ℤ :=
  a i + L * ((x i).val : ℤ)

/-- Exact expansion over integers, retaining only the slope modulo Q. -/
theorem Expr.expansion (e : Expr I) (a : I → ℤ) {L : ℤ}
    (stride : (L : Word t) = 0) (x : I → Word t) :
    ∃ y : ℤ, e.eval (value a L x) = e.eval a + L*y ∧
      (y : Word t) = e.linear t a x := by
  induction e with
  | const n => exact ⟨0, by simp [eval], by simp [linear]⟩
  | input i =>
    refine ⟨(x i).val, rfl, ?_⟩
    simp [linear]
  | add e f ie ih =>
    obtain ⟨y, ey, hy⟩ := ie
    obtain ⟨z, ez, hz⟩ := ih
    refine ⟨y+z, ?_, ?_⟩
    · simp only [eval, ey, ez]
      ring
    · simp [linear, hy, hz]
  | mul e f ie ih =>
    obtain ⟨y, ey, hy⟩ := ie
    obtain ⟨z, ez, hz⟩ := ih
    refine ⟨e.eval a * z + f.eval a * y + L*y*z, ?_, ?_⟩
    · simp only [eval, ey, ez]
      ring
    · simp [linear, hy, hz, stride]


def cache (expr : K → Expr I) (a : I → ℤ) (L : ℤ) (x : I → Word t) (k : K) : ℤ :=
  (expr k).eval (value a L x) % (L * (↑(2^(t+1) : ℕ) : ℤ))

def slopes (t : ℕ) (expr : K → Expr I) (a : I → ℤ) :
    (I → Word t) →ₗ[Word t] (K → Word t) :=
  LinearMap.pi (fun k => (expr k).linear t a)

def expand (expr : K → Expr I) (a : I → ℤ) (L : ℤ) (z : K → Word t) (k : K) : ℤ :=
  ((expr k).eval a + L * (z k).val) % (L * (↑(2^(t+1) : ℕ) : ℤ))

/-- On fixed low digits the entire cache factors through one linear word map. -/
theorem cache_factor (expr : K → Expr I) (a : I → ℤ) {L : ℤ}
    (stride : (L : Word t) = 0) (x : I → Word t) :
    cache expr a L x = expand expr a L (slopes t expr a x) := by
  funext k
  obtain ⟨y, ey, hy⟩ := (expr k).expansion a stride x
  let z := slopes t expr a x k
  have cast : (y : Word t) = ((z.val : ℤ) : Word t) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hy
  have md : y ≡ (z.val : ℤ) [ZMOD (↑(2^(t+1) : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp cast)
  unfold cache expand
  rw [ey]
  have scaled : L*y ≡ L*(z.val : ℤ) [ZMOD L * (↑(2^(t+1) : ℕ) : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [← mul_sub]
    exact mul_dvd_mul_left L md.dvd
  exact scaled.add_left ((expr k).eval a)

variable [Fintype I] [DecidableEq I] [Fintype K]

/-- Uniform random-access converse for arbitrary decoders of polynomial
registers. No assumption on the size of intermediate ordinary integers. -/
theorem polynomial_hits (expr : K → Expr I) (a : I → ℤ) {L : ℤ}
    (stride : (L : Word t) = 0) (read : (K → ℤ) → I → Word t) :
    Fintype.card (Word t) * hits (fun x => read (cache expr a L x)) ≤
      Fintype.card (I → Word t) *
        (Fintype.card I + Fintype.card K * (Fintype.card (Word t) - 1)) := by
  have factor : (fun x => read (cache expr a L x)) =
      (fun x => read (expand expr a L (slopes t expr a x))) :=
    funext fun x => congrArg read (cache_factor expr a stride x)
  rw [factor]
  exact linear_hits (slopes t expr a) (fun z => read (expand expr a L z))

end TensorCuts.Retrieval

end
