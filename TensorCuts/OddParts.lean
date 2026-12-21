module

public import TensorCuts.Descent

/-!
# Odd parts of denominators need no precision budget

The exceptions may contain arbitrary real numbers. Their cost is
measured by two ranks, or simply by two row and column covers.
-/

@[expose] public section

namespace TensorCuts.Change

open Matrix

def LocalInt (x : ℝ) : Prop := ∃ m z : ℤ, Odd m ∧ (m:ℝ)*x = z

def Tame (h : ℕ) (x : ℝ) : Prop := LocalInt ((2:ℝ)^h*x)

theorem odd_add {x y : ℝ} (hx : LocalInt x) (hy : LocalInt y) :
    LocalInt (x+y) := by
  obtain ⟨m,z,hm,hx⟩ := hx
  obtain ⟨n,w,hn,hy⟩ := hy
  refine ⟨m*n,n*z+m*w,hm.mul hn,?_⟩
  push_cast
  rw [← hx,← hy]
  ring

theorem odd_mul {x : ℝ} (hx : LocalInt x) (k : ℤ) : LocalInt (k • x) := by
  obtain ⟨m,z,hm,hx⟩ := hx
  refine ⟨m,k*z,hm,?_⟩
  rw [zsmul_eq_mul,Int.cast_mul,← hx]
  ring

theorem no_half {T : Type} {h : ℕ} {a : T → ℝ} (ha : ∀ i, Tame h (a i)) :
    (1:ℝ)/2 ∉ pool h a := by
  intro hp
  have he : LocalInt ((1:ℝ)/2) := by
    apply Submodule.span_induction (R := ℤ) (p := fun x _ => LocalInt x) _ _ _ _ hp
    · intro x hx
      rcases hx with rfl|⟨i,rfl⟩
      · exact ⟨1,1,by decide,by norm_num⟩
      · exact ha i
    · exact ⟨1,0,by decide,by norm_num⟩
    · exact fun _ _ _ _ => odd_add
    · exact fun k _ _ hy => odd_mul hy k
  obtain ⟨m,z,hm,hz⟩ := he
  have hh : (m:ℝ) = z+z := by linarith
  exact Int.not_even_iff_odd.mpr hm ⟨z,by exact_mod_cast hh⟩

theorem tame_rat {h : ℕ} {x : ℝ} (hx : Tame h x) : ∃ u : ℚ, x = u := by
  obtain ⟨m,z,hm,hx⟩ := hx
  have hn : m ≠ 0 := by
    rintro rfl
    exact Int.not_even_iff_odd.mpr hm (by simp)
  refine ⟨z / ((m:ℚ)*2^h),?_⟩
  push_cast
  rw [eq_div_iff (mul_ne_zero (Int.cast_ne_zero.mpr hn) (by positivity)),← hx]
  ring

theorem rational_difference {h b : ℕ} {x y : ℝ} (hx : Grid b (x+y)) (hy : Tame h x) :
    ∃ u : ℚ, y = u := by
  obtain ⟨r,hr⟩ := tame_rat hy
  obtain ⟨s,hs⟩ := tame_rat (x := x+y) (h := b) (by
    obtain ⟨z,hz⟩ := hx
    exact ⟨1,z,by decide,by rw [Int.cast_one,one_mul,hz]⟩)
  refine ⟨s-r,?_⟩
  rw [Rat.cast_sub,← hr,← hs]
  ring

variable {I J : Type} [Fintype I] [Fintype J]

theorem odd_parts (E : I × J ≃ I × J) {A B : Matrix I J ℝ} {q b h : ℕ}
    (hq : 0 < q) (hle : b ≤ h) (hg : ∀ x, Grid b (joint E A B x))
    (ha : ∀ i j, Tame h (A i j))
    (U : I × J → ℝ)
    (hu : ∀ x, ∃ w : ℤ, U x = joint E A B x + (2:ℝ)^q*w) :
    Release E U q h A.rank B.rank := by
  have hb : Stable B B.rank := rational B (by
    intro i j
    let x := E.symm (i,j)
    have hx : E x = (i,j) := E.apply_symm_apply _
    simpa only [hx] using rational_difference (hg x) (ha x.1 x.2))
  exact descend E (rational A (fun i j => tame_rat (ha i j))) hb hq hle hg
    (no_half (fun x => ha x.1 x.2)) U hu

theorem sparse (E : I × J ≃ I × J) {A B C : Matrix I J ℝ} {q b h k l : ℕ}
    (hk : C.rank ≤ k) (hl : (move E C).rank ≤ l)
    (hq : 0 < q) (hle : b ≤ h) (hg : ∀ x, Grid b (joint E A B x))
    (ha : ∀ i j, Tame h (A i j - C i j))
    (U : I × J → ℝ)
    (hu : ∀ x, ∃ w : ℤ, U x = joint E A B x + (2:ℝ)^q*w) :
    Release E U q h (A.rank+k) (B.rank+l) := by
  have he : joint E (A-C) (B+move E C) = joint E A B := by
    funext x
    simp only [joint,Matrix.sub_apply,Matrix.add_apply,move,Matrix.of_apply,Prod.mk.eta,
      Equiv.symm_apply_apply]
    ring
  obtain ⟨P,Q,hp,hq',h₁,h₂,h₃⟩ := odd_parts E (A := A-C) (B := B+move E C)
    hq hle (by rwa [he]) ha U (by rwa [he])
  refine ⟨P,Q,hp.trans ?_,hq'.trans ?_,h₁,h₂,h₃⟩
  · refine le_trans ?_ (Nat.add_le_add_left hk A.rank)
    simpa [sub_eq_add_neg] using rank_linear 1 (-1) A C
  · refine le_trans ?_ (Nat.add_le_add_left hl B.rank)
    simpa using rank_linear 1 1 B (move E C)

theorem cover_rank {A : Matrix I J ℝ} {r : ℕ} (h : Covers A r) : A.rank ≤ r := by
  have hb := cover_bound h (LinearMap.id : ScalarMap)
  have he : A.map (LinearMap.id : ScalarMap) = A := by ext; rfl
  rwa [he] at hb

end TensorCuts.Change
