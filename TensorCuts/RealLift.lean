module

public import TensorCuts.RealBound

/-! Binary-linear involutions for powers in a graded algebra. -/
@[expose] public section
noncomputable section
namespace TensorCuts.RealLift

open Finset TensorCuts.RealTower
open scoped Classical

/-- The index is the degree of the left factor. Each homogeneous component
uses the same additive group R. No commutativity of products is needed. -/
structure ProductLaw (R : Type) [AddCommGroup R] where
  mul : ℕ → R → R → R
  left : ∀ i a b c, mul i (a+b) c = mul i a c + mul i b c
  right : ∀ i a b c, mul i a (b+c) = mul i a b + mul i a c
  assoc : ∀ i j a b c, mul (i+j) (mul i a b) c = mul i a (mul j b c)
  dup : ∀ a : R, a+a=0

namespace ProductLaw

variable {R : Type} [AddCommGroup R] (L : ProductLaw R)

/-- The second coordinate has degree k higher than the first.
Products of two second coordinates vanish. -/
def split (k : ℕ) : ProductLaw (R × R) where
  mul i x y := (L.mul i x.1 y.1, L.mul i x.1 y.2 + L.mul (i+k) x.2 y.1)
  left := by
    intros
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, L.left]
    ac_rfl
  right := by
    intros
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, L.right]
    ac_rfl
  assoc := by
    intro i j a b c
    apply Prod.ext
    · exact L.assoc i j a.1 b.1 c.1
    · dsimp
      rw [L.left, L.assoc, Nat.add_assoc i j k, L.assoc i (j+k),
        show i+(j+k)=i+k+j by omega, L.assoc (i+k) j, L.right, add_assoc]
  dup := fun x => Prod.ext (L.dup x.1) (L.dup x.2)

/-- Degree 2^h, obtained by repeated squaring. -/
def power : ℕ → R → R
  | 0, u => u
  | h+1, u => L.mul (2^h) (power h u) (power h u)

/-- In characteristic two the commutator is a sum. -/
def bracket (i j : ℕ) (u a : R) := L.mul i u a + L.mul j a u

theorem commute (h : ℕ) (u : R) :
    L.mul 1 u (L.power h u) = L.mul (2^h) (L.power h u) u := by
  induction h with
  | zero => rfl
  | succ h ih =>
    let b := 2^h
    let p := L.power h u
    rw [power, ← L.assoc 1, ih, Nat.add_comm 1, L.assoc b 1, ih,
      show 2^(h+1)=b+b by unfold b; rw [pow_succ]; omega, L.assoc b b]

theorem square_bracket (b k : ℕ) (p a : R) :
    L.mul b p (L.bracket b k p a) + L.mul (b+k) (L.bracket b k p a) p =
      L.bracket (b+b) k (L.mul b p p) a := by
  unfold bracket
  rw [L.right, L.left, L.assoc b b, L.assoc b k, Nat.add_comm b k, L.assoc k b]
  rw [add_assoc, ← add_assoc (L.mul b p (L.mul k a p)), L.dup, zero_add]

theorem lift_power (h k : ℕ) (u a : R) :
    (L.split k).power h (u,L.bracket 1 k u a) =
      (L.power h u,L.bracket (2^h) k (L.power h u) a) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [power, ih, power, show 2^(h+1)=2^h+2^h by rw [pow_succ]; omega]
    exact Prod.ext rfl (L.square_bracket _ _ _ _)

theorem bracket_fixed (h : ℕ) (u a : R) :
    L.bracket 1 (2^h) u (a+L.power h u) = L.bracket 1 (2^h) u a := by
  unfold bracket
  rw [L.right, L.left, L.commute, add_add_add_comm, L.dup, add_zero]

theorem bracket_add (k : ℕ) (u v a : R) :
    L.bracket 1 k (u+v) a = L.bracket 1 k u a + L.bracket 1 k v a := by
  unfold bracket
  rw [L.left, L.right, add_add_add_comm]

def input (k : ℕ) (u : R) (f : R × R) := (u,L.bracket 1 k u f.1)
def output (k : ℕ) (f : R × R) := L.mul k f.1 f.1 + f.2

theorem new_input (h : ℕ) (u : R) (f : R × R) :
    L.input (2^h) u (f + (L.split (2^h)).power h (L.input (2^h) u f)) =
      L.input (2^h) u f := by
  unfold input
  rw [L.lift_power]
  exact Prod.ext rfl (L.bracket_fixed h u f.1)

theorem new_output (h : ℕ) (u : R) (f : R × R) :
    L.output (2^h) (f + (L.split (2^h)).power h (L.input (2^h) u f)) =
      L.output (2^h) f + L.power (h+1) u := by
  unfold output input
  rw [L.lift_power, power]
  let a := f.1
  let p := L.power h u
  let b := 2^h
  simp only [Prod.fst_add, Prod.snd_add, L.left, L.right]
  calc
    _ = L.mul b a a + f.2 + L.mul b p p +
          (L.bracket b b p a + L.bracket b b p a) := by
      unfold bracket a p b
      ac_rfl
    _ = _ := by rw [L.dup,add_zero]

/-- The lifting step keeps the state of the lower-level construction
over the two-component algebra. No second independent construction is used. -/
theorem realize [Fintype R] (h : ℕ) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Fintype X) (D : X → R → X) (W : X → R),
      Fintype.card X = Fintype.card R ^ (2^h) ∧ (∀ x : X, x+x=0) ∧
      (∀ x u v, D x (u+v) = D x u + D x v) ∧
      (∀ x u, D (x + D x u) u = D x u) ∧
      ∀ x u, W (x + D x u) = W x + L.power h u := by
  induction h generalizing R with
  | zero =>
    exact ⟨R, inferInstance, inferInstance, fun _ u => u, id, by simp, L.dup,
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ h ih =>
    obtain ⟨X, _, _, D, W, card, dup, lin, inv, jump⟩ := ih (L.split (2^h))
    refine ⟨X, inferInstance, inferInstance, fun x u => D x (L.input (2^h) u (W x)),
      fun x => L.output (2^h) (W x), ?_, dup, ?_, ?_, ?_⟩
    · rw [card, Fintype.card_prod, ← pow_two, pow_succ' 2 h, pow_mul]
    · intro x u v
      rw [← lin]
      exact congrArg (D x) (Prod.ext rfl (L.bracket_add _ _ _ _))
    · intro x u
      dsimp only
      rw [jump, L.new_input, inv]
    · intro x u
      dsimp only
      rw [jump, L.new_output]

end ProductLaw

variable {K : Type} [Field K] [CharP K 2]

theorem fourth_linear (i : ℕ) (x y : K) :
    (x+y)^(4^i) = x^(4^i) + y^(4^i) := by
  rw [show 4=2^2 by decide, ← pow_mul]
  exact linearPow _ x y

/-- The graded product represents composition of maps z ↦ a z^(4^i). -/
def frobeniusLaw (K : Type) [Field K] [CharP K 2] : ProductLaw K where
  mul i x y := x * y^(4^i)
  left := by intros; rw [add_mul]
  right := by intros; rw [fourth_linear, mul_add]
  assoc := by
    intro i j a b c
    rw [pow_add, mul_pow, ← pow_mul, Nat.mul_comm (4^j), mul_assoc]
  dup := RealSquares.dup

omit [CharP K 2] in
theorem H_add (i j : ℕ) (u : K) : H (i+j) u = H i u * (H j u)^(4^i) := by
  induction i with
  | zero => simp [H]
  | succ i ih =>
    rw [Nat.succ_add, H, ih, H, pow_succ 4 i, pow_mul]
    ring

theorem powers (h : ℕ) (u : K) : (frobeniusLaw K).power h u = H (2^h) u := by
  induction h with
  | zero => simp [ProductLaw.power, H]
  | succ h ih =>
    rw [ProductLaw.power, ih, show 2^(h+1)=2^h+2^h by rw [pow_succ]; omega, H_add]
    rfl

theorem motion (K : Type) [Field K] [CharP K 2] [Fintype K] (h : ℕ) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Fintype X), (∀ x : X, x+x=0) ∧
      Fintype.card X = Fintype.card K ^ (2^h) ∧ Nonempty (Motion K X (2^h)) := by
  obtain ⟨X, _, _, D, W, card, dup, lin, inv, jump⟩ := (frobeniusLaw K).realize h
  refine ⟨X, inferInstance, inferInstance, dup, card, ⟨⟨D, fun x => W x ^ 2, lin, inv, ?_⟩⟩⟩
  intro x u
  rw [jump, RealSquares.square, powers]

def sizeAt (h : ℕ) := (2*2^h+1)*(2^h+1)

theorem chooseLevel (m : ℕ) (hm : 6 ≤ m) :
    ∃ h : ℕ, sizeAt h ≤ m ∧ Nat.sqrt (m/2) < 2*2^h+1 := by
  let fits := fun j => sizeAt j ≤ m
  have f : fits 0 := hm
  let h := Nat.findGreatest fits m
  have fit : sizeAt h ≤ m := Nat.findGreatest_spec (Nat.zero_le m) f
  have p : 2^h ≤ m :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (show 0 < 2*2^h+1 by omega)).trans fit)
  have lt : h < m := lt_of_lt_of_le Nat.lt_two_pow_self p
  have gap : m < sizeAt (h+1) :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P := fits) (n := m) (k := h+1)
      (show h < h+1 by omega) (by omega))
  refine ⟨h, fit, Nat.sqrt_lt.mpr ?_⟩
  have bound : m < 2*((2*2^h+1)*(2*2^h+1)) := by
    apply lt_of_lt_of_le gap
    unfold sizeAt
    rw [pow_succ' 2 h, ← mul_assoc 2 (2*2^h+1) (2*2^h+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem count_bound {m n s r : ℕ} (hi : 2^m ≤ 2*n) (hs : Nat.sqrt (m/2) < s)
    (count : r * 2^s = (2^m)^2) :
    r * 2^Nat.sqrt (m/2) ≤ 2*n^2 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
  calc
    _ = r * 2^(Nat.sqrt (m/2)+1) := by rw [pow_succ, mul_assoc]
    _ ≤ r * 2^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)
    _ = (2^m)^2 := count
    _ ≤ (2*n)^2 := Nat.pow_le_pow_left hi 2
    _ = _ := by ring

/-- A bound smaller than n² divided by any fixed power of log n.
The coefficient of every bilinear term is a real sign, with zero padding. -/
theorem all_sizes (n : ℕ) (hn : 32 ≤ n) :
    ∃ (k : ℕ) (K X : Type) (_ : Field K) (_ : AddCommGroup X)
      (_ : Fintype K) (_ : Fintype X) (M : Motion K X k) (e : Fin n ↪ (K × X)),
      Fintype.card (X × K × X) * 2^Nat.sqrt (bitsNeeded n / 2) ≤ 2*n^2 ∧
      ∀ P Q : Fin n → ℝ,
        (∑ x, ∑ a, ∑ b, (∑ r, term M (pad e P) (pad e Q) r x a b)^2) =
        (∑ i, P i^2) * (∑ i, Q i^2) := by
  let m := bitsNeeded n
  have m6 : 6 ≤ m :=
    Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (show 2^5 ≤ n from hn))
  have lo : n < 2^m := Nat.lt_pow_succ_log_self (by decide) n
  have hi : 2^m ≤ 2*n := by
    unfold m bitsNeeded
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨h, fit, hs⟩ := chooseLevel m m6
  let k := 2^h
  let L := GaloisField 2 (2*k+1)
  let _ : Fintype L := Fintype.ofFinite _
  have q : Fintype.card L = 2^(2*k+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by omega)
  obtain ⟨Z, _, _, hz, count, ⟨D⟩⟩ := motion L h
  let l := m - sizeAt h
  let Y := Z × (Fin l → ZMod 2)
  have y2 (y : Y) : y+y=0 :=
    Prod.ext (hz y.1) (funext fun i => RealSquares.dup (y.2 i))
  have z : Fintype.card Y * Fintype.card L = 2^m := by
    unfold Y
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.mul_right_comm, count, ← pow_succ, q, ← pow_mul, ← pow_add]
    exact congrArg (fun a : ℕ => 2^a) (Nat.add_sub_of_le fit)
  have hle : Fintype.card (Fin n) ≤ Fintype.card (L × Y) := by
    rw [Fintype.card_fin, Fintype.card_prod, mul_comm, z]
    exact lo.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨k, L, Y, inferInstance, inferInstance, inferInstance, inferInstance, idle D l, e,
    count_bound hi hs ?_, ?_⟩
  · rw [Fintype.card_prod Y (L × Y), Fintype.card_prod L Y]
    change _ * 2^(2*k+1) = _
    rw [← q, ← z]
    ring
  · intro P Q
    rw [identity q y2, pad_sum, pad_sum]

end TensorCuts.RealLift
