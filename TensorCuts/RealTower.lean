module

public import TensorCuts.RealSquares
public import Mathlib.Data.Fintype.Prod

/-! An unbounded family of real composition identities from binary-linear displacements. -/
@[expose] public section
noncomputable section
namespace TensorCuts.RealTower

open Finset
open TensorCuts.RealSquares (dup square sw shift_r)
open scoped Classical
variable {K A B : Type} [Field K] [CharP K 2] [AddCommGroup A] [AddCommGroup B]

/-- A shared state and a second state receiving the auxiliary argument v. -/
structure Device (K A B : Type) [Field K] [AddCommGroup A] [AddCommGroup B]
    (h : K → K) where
  d : A → K → A
  e : A → B → K → K → B
  f : A → B → K
  lin : ∀ x u w, d x (u+w) = d x u + d x w
  lin₂ : ∀ x y u v w z, e x y (u+w) (v+z) = e x y u v + e x y w z
  inv : ∀ x u, d (x+d x u) u = d x u
  inv₂ : ∀ x y u v, e (x+d x u) (y+e x y u v) u v = e x y u v
  jump : ∀ x y u v, f (x+d x u) (y+e x y u v) = f x y + h u * v

variable {h : K → K}

def base (K : Type) [Field K] : Device K Unit K (fun _ => 1) where
  d _ _ := ()
  e _ _ _ v := v
  f _ y := y
  lin := by intros; rfl
  lin₂ := by intros; rfl
  inv := by intros; rfl
  inv₂ := by intros; rfl
  jump := by intros; simp

theorem linearPow (n : ℕ) (u v : K) : (u+v)^(2^n) = u^(2^n) + v^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ 2 n, pow_mul, ih, square]

def twist (D : Device K A B h) (q : K → K)
    (lq : ∀ u v, q (u+v) = q u + q v) (sq : ∀ v, q v ^ 2 = v) :
    Device K A B (fun u => h u ^ 2) where
  d := D.d
  e x y u v := D.e x y u (q v)
  f x y := D.f x y ^ 2
  lin := D.lin
  lin₂ := by intros; rw [lq, D.lin₂]
  inv := D.inv
  inv₂ := by intros; rw [D.inv₂]
  jump := by intros; rw [D.jump, square, mul_pow, sq]

theorem stable (a b c u v : K) : (a+c*u)*v+(b+c*v)*u = a*v+b*u := by
  calc
    _ = a*v+b*u+(c*u*v+c*u*v) := by ring
    _ = _ := by rw [dup, add_zero]

theorem nextJump (a b c w u v : K) :
    (a+c*u)*(b+c*v) + (w+c*(a*v+b*u)) = a*b+w + u*c^2*v := by
  calc
    _ = a*b+w + u*c^2*v + (c*(a*v+b*u)+c*(a*v+b*u)) := by ring
    _ = _ := by rw [dup, add_zero]

def extend (D : Device K A B h) : Device K (A × B) (B × B) (fun u => u * h u ^ 2) where
  d x u := (D.d x.1 u, D.e x.1 x.2 u u)
  e x y u v := (D.e x.1 y.1 u v, D.e x.1 y.2 u (D.f x.1 x.2 * v + D.f x.1 y.1 * u))
  f x y := D.f x.1 x.2 * D.f x.1 y.1 + D.f x.1 y.2
  lin := by intros; rw [D.lin, D.lin₂]; rfl
  lin₂ := by
    intro x y u v w z
    rw [D.lin₂, show D.f x.1 x.2 * (v+z) + D.f x.1 y.1 * (u+w) =
          (D.f x.1 x.2*v + D.f x.1 y.1*u) + (D.f x.1 x.2*z + D.f x.1 y.1*w) by ring,
        D.lin₂]
    rfl
  inv := by intros; simp only [Prod.fst_add, Prod.snd_add, D.inv, D.inv₂]
  inv₂ := by
    intros
    simp only [Prod.fst_add, Prod.snd_add, D.inv₂, D.jump, stable]
  jump := by
    intros
    simp only [Prod.fst_add, Prod.snd_add, D.jump]
    exact nextJump _ _ _ _ _ _

def H : ℕ → K → K
  | 0, _ => 1
  | j+1, u => u * (H j u ^ 2)^2

theorem tower (q : K → K) (lq : ∀ u v, q (u+v) = q u + q v) (sq : ∀ v, q v ^ 2 = v)
    [Fintype K] (j : ℕ) :
    ∃ (A B : Type) (_ : AddCommGroup A) (_ : AddCommGroup B) (_ : Fintype A) (_ : Fintype B),
    (∀ x : A, x+x=0) ∧ (∀ y : B, y+y=0) ∧
    Fintype.card A * Fintype.card K = Fintype.card K ^ (2^j) ∧
    Fintype.card B = Fintype.card K ^ (2^j) ∧ Nonempty (Device K A B (H j)) := by
  induction j with
  | zero =>
    refine ⟨Unit, K, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ => rfl, dup, ?_, ?_, ⟨base K⟩⟩ <;> simp
  | succ j ih =>
    obtain ⟨A, B, _, _, _, _, hA, hB, a, b, ⟨D⟩⟩ := ih
    refine ⟨A × B, B × B, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => Prod.ext (hA x.1) (hB x.2), fun y => Prod.ext (hB y.1) (hB y.2),
      ?_, ?_, ⟨extend (twist D q lq sq)⟩⟩
    · rw [Fintype.card_prod, mul_right_comm, a, b, pow_succ 2 j, pow_mul, pow_two]
    · rw [Fintype.card_prod, b, pow_succ 2 j, pow_mul, pow_two]

omit [CharP K 2] in
theorem exponent (k : ℕ) (u : K) :
    u * (u * (H k u ^ 2)^3) = u^(2^(2*k+1)) := by
  induction k with
  | zero => simp [H, pow_two]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add 2 (2*k+1), pow_mul, ← ih, H]
    ring

def trace : ℕ → K → K
  | 0, _ => 0
  | j+1, z => trace j z + z^(2^j)

theorem trace_add (n : ℕ) (x y : K) : trace n (x+y) = trace n x + trace n y := by
  induction n with
  | zero => simp [trace]
  | succ n ih => rw [trace, trace, trace, linearPow, ih]; ring

theorem trace_one (j : ℕ) : trace (2*j+1) (1:K) = 1 := by
  induction j with
  | zero => simp [trace]
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, trace, trace, ih, one_pow, one_pow, dup, zero_add]

omit [CharP K 2] in
theorem trace_shift (n : ℕ) (z : K) :
    trace n (z^2) + z = trace n z + z^(2^n) := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [trace, trace, add_right_comm, ih, pow_succ' 2 n, pow_mul]

theorem trace_sq (n : ℕ) (z : K) : trace n z ^ 2 = trace n (z^2) := by
  induction n with
  | zero => simp [trace]
  | succ n ih => rw [trace, trace, square, ih, ← pow_mul, mul_comm (2^n) 2, pow_mul]

def sign (n : ℕ) (z : K) : ℝ := if trace n z = 0 then 1 else -1

variable [Fintype K] {k : ℕ} (size : Fintype.card K = 2^(2*k+1))
include size

omit [CharP K 2] in
theorem trace_frob (z : K) : trace (2*k+1) (z^2) = trace (2*k+1) z := by
  apply add_right_cancel (b := z)
  rw [trace_shift, ← size, FiniteField.pow_card]

theorem bits (z : K) : trace (2*k+1) z = 0 ∨ trace (2*k+1) z = 1 := by
  let t := trace (2*k+1) z
  have hs : t^2 = t := (trace_sq _ _).trans (trace_frob size z)
  exact (mul_eq_zero.mp (show t * (t-1) = 0 by
    rw [mul_sub, mul_one, ← sq, hs, sub_self])).imp_right sub_eq_zero.mp

theorem sign_add (a b : K) : sign (2*k+1) (a+b) = sign (2*k+1) a * sign (2*k+1) b := by
  unfold sign
  rw [trace_add]
  rcases bits size a with ha|ha <;> rcases bits size b with hb|hb <;> simp [ha,hb,dup]

theorem sign_change (w u : K) (hu : u ≠ 0) :
    sign (2*k+1) (u*(w+H k u^2)^3) = -sign (2*k+1) (u*w^3) := by
  let t := H k u ^ 2
  have eq : u*t^3 = 1 := by
    apply mul_left_cancel₀ hu
    rw [mul_one, show u*(u*t^3) = _ from exponent k u, ← size, FiniteField.pow_card]
  have c : u*t*w^2 = (u*t^2*w)^2 := by
    calc
      _ = u*t*w^2 * (u*t^3) := by rw [eq, mul_one]
      _ = _ := by ring
  have form : u*(w+t)^3 = u*w^3 + (u*t*w^2 + u*t^2*w) + u*t^3 := by
    rw [show 3=2+1 by decide, pow_succ, square]
    ring
  change sign _ (u*(w+t)^3) = _
  unfold sign
  rw [form, eq, c, trace_add, trace_one, trace_add, trace_add, trace_frob size, dup, add_zero]
  rcases bits size (u*w^3) with h|h <;> simp [h,dup]

omit size
/-- A displacement and a scalar observable with a prescribed difference. -/
structure Motion (K X : Type) [Field K] [AddCommGroup X] (k : ℕ) where
  d : X → K → X
  w : X → K
  lin : ∀ x u v, d x (u+v) = d x u + d x v
  inv : ∀ x u, d (x+d x u) u = d x u
  jump : ∀ x u, w (x+d x u) = w x + H k u ^ 2

def finish {j : ℕ} (D : Device K A B (H j)) (q : K → K)
    (lq : ∀ u v, q (u+v) = q u + q v) (sq : ∀ v, q v ^ 2 = v) :
    Motion K (A × B) (j+1) where
  d x u := (D.d x.1 u, D.e x.1 x.2 u (q (q u)))
  w x := D.f x.1 x.2 ^ 8
  lin := by intros; rw [lq, lq, D.lin, D.lin₂]; rfl
  inv := by intros; simp only [Prod.fst_add, Prod.snd_add, D.inv, D.inv₂]
  jump := by
    intro x u
    simp only [Prod.fst_add, Prod.snd_add, D.jump, H]
    rw [show 8=2^3 by decide, linearPow, mul_pow,
      show q (q u) ^ (2^3) = u^2 by
        rw [show 2^3=2*2*2 by decide, pow_mul, pow_mul, sq, sq]]
    ring

include size in
theorem motions (j : ℕ) (hk : k=j+1) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Fintype X), (∀ x : X, x+x=0) ∧
      Fintype.card X * Fintype.card K = Fintype.card K ^ (2^k) ∧ Nonempty (Motion K X k) := by
  subst k
  let q := fun z : K => z ^ (2^(2*(j+1)))
  have sq (z : K) : q z ^ 2 = z := by
    unfold q
    rw [← pow_mul, ← pow_succ, ← size, FiniteField.pow_card]
  obtain ⟨A, B, _, _, _, _, hA, hB, a, b, ⟨D⟩⟩ := tower q (linearPow _) sq j
  refine ⟨A × B, inferInstance, inferInstance, fun x => Prod.ext (hA x.1) (hB x.2),
    ?_, ⟨finish D q (linearPow _) sq⟩⟩
  rw [Fintype.card_prod, mul_right_comm, a, b, pow_succ 2 j, pow_mul, pow_two]

variable {X : Type} [AddCommGroup X] [Fintype X] (hx : ∀ x : X, x+x=0)
  (M : Motion K X k) (P Q : K → X → ℝ)

def term (r : K) (x : X) (a : K) (b : X) : ℝ :=
  sign (2*k+1) (r * M.w x ^ 3) * P r (b + M.d x r) * Q (a+r) (b + M.d x r + x)

omit [Fintype K] [CharP K 2] [Fintype X] in
include hx in
theorem cancelX (x y : X) : x+y+y=x := by rw [add_assoc,hx,add_zero]

omit [Fintype K] [CharP K 2] [Fintype X] in
include hx in
theorem move_twice (u : K) : Function.Involutive (fun x => x + M.d x u) := by
  intro x
  dsimp
  rw [M.inv,cancelX hx]

omit [Fintype K] [CharP K 2] [Fintype X] in
include hx in
theorem swap_points (r s : K) (x b : X) :
    let y := x + M.d x (r+s)
    let c := b + (M.d x r + M.d y r)
    c + M.d y r = b + M.d x r ∧ c + M.d y s = b + M.d x s ∧
    b + M.d x r + y = b + M.d x s + x ∧ b + M.d x s + y = b + M.d x r + x := by
  intro y c
  have t : M.d y r + M.d y s = M.d x r + M.d x s := by
    rw [← M.lin, ← M.lin]; exact M.inv _ _
  have z : c + M.d y r = b + M.d x r := by
    unfold c; rw [← add_assoc, cancelX hx]
  have f (r s : K) : b + M.d x r + (x + M.d x (r+s)) = b + M.d x s + x := by
    rw [M.lin, add_comm x, ← add_assoc, ← add_assoc, cancelX hx]
  refine ⟨z, ?_, f r s, ?_⟩
  · calc
      _ = c + M.d y r + (M.d y r + M.d y s) := by rw [← add_assoc, cancelX hx]
      _ = _ := by rw [z, t, ← add_assoc, cancelX hx]
  · unfold y; rw [add_comm r s]; exact f s r

include hx size
omit [Fintype X] in
theorem paired (r s : K) (x : X) (a : K) (b : X) (ne : r ≠ s) :
    let y := x + M.d x (r+s)
    let c := b + (M.d x r + M.d y r)
    term M P Q r y (a+(r+s)) c * term M P Q s y (a+(r+s)) c =
    -(term M P Q r x a b * term M P Q s x a b) := by
  intro y c
  have hu : r+s ≠ 0 := by
    intro bad
    apply ne
    calc
      r = r+s+s := by rw [add_assoc,dup,add_zero]
      _ = s := by rw [bad,zero_add]
  have flip : sign (2*k+1) ((r+s)*M.w y^3) = -sign (2*k+1) ((r+s)*M.w x^3) := by
    unfold y; rw [M.jump, sign_change size _ _ hu]
  simp only [add_mul, sign_add size] at flip
  obtain ⟨p,q,g,l⟩ := swap_points hx M r s x b
  unfold term
  rw [p,q,g,l,shift_r,sw]
  linear_combination
    P r (b+M.d x r) * P s (b+M.d x s) * Q (a+r) (b+M.d x r+x) * Q (a+s) (b+M.d x s+x) * flip

theorem off (r s : K) (ne : r ≠ s) :
    (∑ x, ∑ a, ∑ b, term M P Q r x a b * term M P Q s x a b) = 0 := by
  let f := fun x a b => term M P Q r x a b * term M P Q s x a b
  have t : (∑ x, ∑ a, ∑ b, f x a b) = -(∑ x, ∑ a, ∑ b, f x a b) := by
    simp only [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Function.Involutive.toPerm _ (move_twice hx M (r+s))) _ _ ?_
    intro x
    refine Fintype.sum_equiv (Equiv.addRight (r+s)) _ _ ?_
    intro a
    refine Fintype.sum_equiv (Equiv.addRight (M.d x r + M.d (x + M.d x (r+s)) r)) _ _ ?_
    intro b
    have z := (congrArg Neg.neg (paired size hx M P Q r s x a b ne)).symm
    rw [neg_neg] at z
    exact z
  change (∑ x, ∑ a, ∑ b, f x a b) = 0
  linarith

omit hx size [CharP K 2] in
theorem diag (r : K) :
    (∑ x, ∑ a, ∑ b, term M P Q r x a b * term M P Q r x a b) =
      (∑ b, P r b^2) * (∑ a, ∑ y, Q a y^2) := by
  have t (x : X) (a : K) (b : X) : term M P Q r x a b * term M P Q r x a b =
      P r (b+M.d x r)^2 * Q (a+r) (b+M.d x r+x)^2 := by
    unfold term sign
    split <;> ring
  have u (x : X) (a : K) :
      (∑ b, P r (b+M.d x r)^2 * Q (a+r) (b+M.d x r+x)^2) =
        ∑ b, P r b^2 * Q (a+r) (b+x)^2 :=
    (Fintype.sum_equiv (Equiv.addRight (M.d x r)) _ _ (fun _ => rfl))
  simp only [t,u]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ ?_
  intro a
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun _ => rfl)

theorem identity :
    (∑ x, ∑ a, ∑ b, (∑ r, term M P Q r x a b)^2) =
      (∑ r, ∑ b, P r b^2) * (∑ a, ∑ y, Q a y^2) := by
  have local_sum (r : K) :
      (∑ s, ∑ x, ∑ a, ∑ b, term M P Q r x a b * term M P Q s x a b) =
      (∑ b, P r b^2) * (∑ a, ∑ y, Q a y^2) := by
    rw [Finset.sum_eq_single r, diag M P Q r]
    · exact fun s _ hs => off size hx M P Q r s (Ne.symm hs)
    · simp
  have order (g : X → K → X → K → ℝ) :
      (∑ x, ∑ a, ∑ b, ∑ r, g x a b r) = ∑ r, ∑ x, ∑ a, ∑ b, g x a b r := by
    rw [Finset.sum_comm (f := fun r x => ∑ a, ∑ b, g x a b r)]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm (f := fun r a => ∑ b, g x a b r)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  conv_lhs => simp only [sq, Finset.sum_mul_sum]
  rw [order, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [order]
  exact local_sum r

omit size hx

/-- For each k ≥ 1, take q = 2^(2k+1) and N = q^(2^k).
Two N-square sums multiply into N²/q real bilinear squares. -/
theorem composition (k : ℕ) (hk : 0 < k) :
    ∃ (K X : Type) (_ : Field K) (_ : AddCommGroup X) (_ : Fintype K) (_ : Fintype X)
      (M : Motion K X k),
      Fintype.card K = 2^(2*k+1) ∧
      Fintype.card (K × X) = (2^(2*k+1))^(2^k) ∧
      Fintype.card (X × K × X) * 2^(2*k+1) = ((2^(2*k+1))^(2^k))^2 ∧
      ∀ (P Q : K → X → ℝ), (∑ x, ∑ a, ∑ b, (∑ r, term M P Q r x a b)^2) =
        (∑ r, ∑ b, P r b^2) * (∑ a, ∑ y, Q a y^2) := by
  let L := GaloisField 2 (2*k+1)
  let _ : Fintype L := Fintype.ofFinite _
  have q : Fintype.card L = 2^(2*k+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by omega)
  obtain ⟨Z, _, _, hz, count, ⟨D⟩⟩ := motions q (k-1) (by omega)
  refine ⟨L, Z, inferInstance, inferInstance, inferInstance, inferInstance, D, q, ?_, ?_,
    identity q hz D⟩
  · rw [Fintype.card_prod, mul_comm, count, q]
  · simp only [Fintype.card_prod, ← q, ← count]
    ring

end TensorCuts.RealTower
