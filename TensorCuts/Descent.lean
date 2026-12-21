module

public import TensorCuts.RowCover

/-!
# Replace a pair of real banks by dyadic banks with the identical readout

The final score is on a grid. We test the additive group of only the
first bank. The two arrangements are related by a bijection of entries.
-/

@[expose] public section

namespace TensorCuts.Change

open Matrix

variable {h b q : ℕ}

theorem grid_sub {x y : ℝ} (hx : Grid h (x+y)) (hy : Grid h x) : Grid h y := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  refine ⟨z-w,?_⟩
  push_cast
  rw [mul_add,hw] at hz
  linarith

theorem grid_up {x : ℝ} (hb : b ≤ h) (hx : Grid b x) : Grid h x := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨2^t*z,?_⟩
  push_cast
  rw [pow_add,← hz]
  ring

theorem preserve (f : ScalarMap) {c : ℤ} (hf : f 1 = 1+(2:ℝ)^(q+b)*c)
    {x : ℝ} (hx : Grid b x) :
    Grid b (f x) ∧ ∃ w : ℤ, f x = x+(2:ℝ)^q*w := by
  obtain ⟨z,hz⟩ := hx
  have he : (2:ℝ)^b*f x = z*(1+(2:ℝ)^(q+b)*c) := by
    rw [← scale,hz,← hf]
    simpa only [zsmul_eq_mul,mul_one] using map_zsmul f z (1:ℝ)
  refine ⟨⟨z*(1+2^(q+b)*c),by push_cast; exact he⟩,z*c,?_⟩
  apply mul_left_cancel₀ (show (2:ℝ)^b ≠ 0 by positivity)
  rw [he,mul_add ((2:ℝ)^b),hz,pow_add]
  push_cast
  ring

variable {I J : Type} [Fintype I] [Fintype J]

def joint (E : I × J ≃ I × J) (A B : Matrix I J ℝ) (x : I × J) :=
  A x.1 x.2 + B (E x).1 (E x).2

def Release (E : I × J ≃ I × J) (U : I × J → ℝ) (q h r s : ℕ) : Prop :=
  ∃ P Q : Matrix I J ℝ, P.rank ≤ r ∧ Q.rank ≤ s ∧
    (∀ i j, Grid h (P i j)) ∧ (∀ i j, Grid h (Q i j)) ∧
    ∀ x, ∃ w : ℤ, U x = joint E P Q x + (2:ℝ)^q*w

theorem descend (E : I × J ≃ I × J) {A B : Matrix I J ℝ} {r s : ℕ}
    (ha : Stable A r) (hb : Stable B s) (hq : 0 < q) (hle : b ≤ h)
    (hg : ∀ x, Grid b (joint E A B x))
    (hc : (1:ℝ)/2 ∉ pool h (fun x : I × J => A x.1 x.2))
    (U : I × J → ℝ)
    (hu : ∀ x, ∃ w : ℤ, U x = joint E A B x + (2:ℝ)^q*w) :
    Release E U q h r s := by
  obtain ⟨f,c,hf,hc⟩ := project (n := q+b) (by omega) _ hc
  have he (x : I × J) : joint E (A.map f) (B.map f) x = f (joint E A B x) := by
    simp [joint]
  refine ⟨A.map f,B.map f,ha f,hb f,fun i j => hc (i,j),?_,?_⟩
  · intro i j
    let x := E.symm (i,j)
    have hx : E x = (i,j) := E.apply_symm_apply _
    have hz := grid_up hle (preserve f hf (hg x)).1
    rw [← he] at hz
    have hh := grid_sub hz (hc x)
    simpa only [hx] using hh
  · intro x
    obtain ⟨z,hz⟩ := hu x
    obtain ⟨w,hw⟩ := (preserve f hf (hg x)).2
    refine ⟨z-w,?_⟩
    rw [he,hw,hz]
    push_cast
    ring

def move (E : I × J ≃ I × J) (C : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j => C (E.symm (i,j)).1 (E.symm (i,j)).2

theorem repaired (E : I × J ≃ I × J) {A B C : Matrix I J ℝ} {r s k l : ℕ}
    (ha : Stable A r) (hb : Stable B s)
    (hk : Stable C k) (hl : Stable (move E C) l)
    (hq : 0 < q) (hle : b ≤ h) (hg : ∀ x, Grid b (joint E A B x))
    (hc : (1:ℝ)/2 ∉ pool h (fun x : I × J => (A-C) x.1 x.2))
    (U : I × J → ℝ)
    (hu : ∀ x, ∃ w : ℤ, U x = joint E A B x + (2:ℝ)^q*w) :
    Release E U q h (r+k) (s+l) := by
  have ha' : Stable (A-C) (r+k) := by
    simpa [sub_eq_add_neg] using transfer ha hk (-1)
  have hb' : Stable (B+move E C) (s+l) := by simpa using transfer hb hl 1
  have he : joint E (A-C) (B+move E C) = joint E A B := by
    funext x
    simp only [joint,Matrix.sub_apply,Matrix.add_apply,move,of_apply,Prod.mk.eta,
      Equiv.symm_apply_apply]
    ring
  exact descend E ha' hb' hq hle (by rwa [he]) hc U (by rwa [he])

end TensorCuts.Change
