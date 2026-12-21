module

public import TensorCuts.BitBudget
public import Mathlib.Algebra.Category.Grp.Injective

/-!
# When an additive change of scalars can clear an entire bank

An integer combination giving one half is the only obstruction.
The map has to be additive but need not preserve products.
-/

@[expose] public section

namespace TensorCuts.Change

open Finset Matrix Module

abbrev ScalarMap := ℝ →ₗ[ℤ] ℝ

def Grid (h : ℕ) (x : ℝ) := ∃ z : ℤ, (2:ℝ)^h*x = z

noncomputable def pool {T : Type} (h : ℕ) (a : T → ℝ) : Submodule ℤ ℝ :=
  Submodule.span ℤ (insert 1 (Set.range (fun i => (2:ℝ)^h*a i)))

theorem coord_odd (P : Submodule ℤ ℝ) [Module.Finite ℤ P] (one : (1:ℝ) ∈ P)
    (bad : (1:ℝ)/2 ∉ P) :
    ∃ g : P →ₗ[ℤ] ℤ, Odd (g ⟨1,one⟩) := by
  classical
  let _ : Free ℤ P := Module.free_iff_isTorsionFree.mpr inferInstance
  let B := Module.finBasis ℤ P
  let x : P := ⟨1,one⟩
  by_contra hn
  have all (i : Fin (finrank ℤ P)) : Even ((B.repr x) i) := by
    exact Int.not_odd_iff_even.mp (fun ho => hn ⟨B.coord i,ho⟩)
  choose c hc using all
  let y : P := ∑ i, c i • B i
  have he : x = y+y := by
    calc
      x = ∑ i, (B.repr x) i • B i := (B.sum_repr x).symm
      _ = y+y := by simp only [hc,add_smul,sum_add_distrib,y]
  have h1 : (1:ℝ) = y.val+y.val := congrArg Subtype.val he
  exact bad (by rw [show (1:ℝ)/2 = y.val by linarith]; exact y.property)

theorem odd_inverse {d : ℤ} (ho : Odd d) (n : ℕ) :
    ∃ a b : ℤ, a*d = 1+2^n*b := by
  have hc : IsCoprime d 2 := by
    obtain ⟨k,rfl⟩ := ho
    exact ⟨1,-k,by ring⟩
  obtain ⟨a,b,he⟩ := hc.pow_right (n := n)
  exact ⟨a,-b,by linarith⟩

theorem half_test (P : Submodule ℤ ℝ) [Module.Finite ℤ P] (one : (1:ℝ) ∈ P)
    {n : ℕ} (hn : 0 < n) :
    (1:ℝ)/2 ∉ P ↔ ∃ (f : ScalarMap) (b : ℤ),
      f 1 = 1+(2:ℝ)^n*b ∧ ∀ x ∈ P, ∃ z : ℤ, f x = z := by
  constructor
  · intro hp
    obtain ⟨g,ho⟩ := coord_odd P one hp
    obtain ⟨a,b,hi⟩ := odd_inverse ho n
    let k := (LinearMap.toSpanSingleton ℤ ℝ (a:ℝ)).comp g
    obtain ⟨f,hf⟩ := (Module.Baer.of_divisible ℝ).injective.out
      P.subtype P.subtype_injective k
    have key (x : ℝ) (h : x ∈ P) : f x = ((a*g ⟨x,h⟩ : ℤ):ℝ) := by
      rw [show f x = k ⟨x,h⟩ from hf ⟨x,h⟩]
      simp [k,LinearMap.toSpanSingleton_apply,zsmul_eq_mul,mul_comm]
    refine ⟨f,b,?_,fun x h => ⟨_,key x h⟩⟩
    rw [key 1 one,hi]
    push_cast
    rfl
  · rintro ⟨f,b,hf,hi⟩ hp
    obtain ⟨z,hz⟩ := hi _ hp
    have he : f 1 = (z:ℝ)+z := by
      have hx := map_add f ((1:ℝ)/2) (1/2)
      rw [show (1:ℝ)/2+1/2 = 1 by norm_num,hz] at hx
      exact hx
    rw [hf] at he
    have he' : 1+2^n*b = z+z := by exact_mod_cast he
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ] at he'
    have : 1+2*(2^m*b) = z+z := by linarith
    omega

theorem scale (f : ScalarMap) (h : ℕ) (x : ℝ) :
    f ((2:ℝ)^h*x) = (2:ℝ)^h*f x := by
  simpa [zsmul_eq_mul] using map_zsmul f ((2:ℤ)^h) x

theorem project {T : Type} [Finite T] {h n : ℕ} (hn : 0 < n) (a : T → ℝ)
    (hp : (1:ℝ)/2 ∉ pool h a) :
    ∃ (f : ScalarMap) (b : ℤ), f 1 = 1+(2:ℝ)^n*b ∧ ∀ i, Grid h (f (a i)) := by
  let _ : Module.Finite ℤ (pool h a) :=
    Module.Finite.span_of_finite ℤ ((Set.finite_range _).insert _)
  obtain ⟨f,b,hf,hi⟩ := (half_test (pool h a)
    (Submodule.subset_span (Set.mem_insert _ _)) hn).mp hp
  refine ⟨f,b,hf,fun i => ?_⟩
  obtain ⟨z,hz⟩ := hi ((2:ℝ)^h*a i)
    (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i,rfl⟩))
  exact ⟨z,(scale f h (a i)).symm.trans hz⟩

end TensorCuts.Change
