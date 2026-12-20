module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring

/-!
# A small generating set of input positions

Every linear map between equal-width word arrays has a set of at most
one input position per output word whose columns generate the full range.
We count parities using the doubling map on the range.
-/
@[expose] public section

namespace TensorCuts.Retrieval

open Finset

abbrev Word (t : ℕ) := ZMod (2^(t+1))

variable {I K : Type} {t : ℕ}

def Supported (S : Finset I) (x : I → Word t) : Prop :=
  ∀ i, i ∉ S → x i = 0

def Covers (F : (I → Word t) →ₗ[Word t] (K → Word t)) (S : Finset I) : Prop :=
  ∀ x, ∃ y, Supported S y ∧ F y = F x

private def parity (t : ℕ) : Word t →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero t)) (ZMod 2)

private theorem unit_of_parity {x : Word t} (odd : parity t x ≠ 0) : IsUnit x := by
  have ho : Odd x.val := by
    change (ZMod.castHom _ (ZMod 2)) x ≠ 0 at odd
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Ne, ZMod.natCast_eq_zero_iff] at odd
    rw [Nat.odd_iff]
    have hh : x.val % 2 ≠ 0 := fun h => odd (Nat.dvd_of_mod_eq_zero h)
    omega
  have cop := (Nat.coprime_two_right.mpr ho).pow_right (t+1)
  have hu := (ZMod.isUnit_iff_coprime x.val (2^(t+1))).mpr cop
  rwa [ZMod.natCast_zmod_val] at hu

/-- The top bit disambiguates the two possible preimages under doubling. -/
private def top (x : Word t) : Fin 2 :=
  ⟨if x.val < 2^t then 0 else 1, by split <;> decide⟩

private theorem double_inj {x y : Word t} (eq : x+x = y+y) (hi : top x = top y) : x = y := by
  have hx : x.val < 2^t * 2 := (ZMod.val_lt x).trans_eq (pow_succ _ _)
  have hy : y.val < 2^t * 2 := (ZMod.val_lt y).trans_eq (pow_succ _ _)
  have h : (x.val + x.val) % (2^t*2) = (y.val + y.val) % (2^t*2) := by
    rw [← pow_succ, ← ZMod.val_add, ← ZMod.val_add, eq]
  have hbit := congrArg Fin.val hi
  simp only [top] at hbit
  apply ZMod.val_injective
  by_cases low : x.val < 2^t
  · have low' : y.val < 2^t := by split_ifs at hbit; omega
    rw [Nat.mod_eq_of_lt (show x.val + x.val < 2^t * 2 by omega),
        Nat.mod_eq_of_lt (show y.val + y.val < 2^t * 2 by omega)] at h
    omega
  · have large : ¬y.val < 2^t := by split_ifs at hbit; omega
    rw [Nat.mod_eq_sub_mod (show 2^t * 2 ≤ x.val + x.val by omega),
        Nat.mod_eq_sub_mod (show 2^t * 2 ≤ y.val + y.val by omega),
        Nat.mod_eq_of_lt (show x.val + x.val - 2^t * 2 < 2^t * 2 by omega),
        Nat.mod_eq_of_lt (show y.val + y.val - 2^t * 2 < 2^t * 2 by omega)] at h
    omega


variable {F : (I → Word t) →ₗ[Word t] (K → Word t)} {S : Finset I}

private theorem same_parity (cover : Covers F S)
    (least : ∀ T, Covers F T → S.card ≤ T.card)
    {x y : I → Word t} (hx : Supported S x) (hy : Supported S y) (equal : F x = F y)
    (i : I) (hi : i ∈ S) : parity t (x i) = parity t (y i) := by
  classical
  by_contra ne
  let z := x-y
  have zero : F z = 0 := by simp [z, equal]
  have unit : IsUnit (z i) := unit_of_parity (by simp [z, sub_eq_zero, ne])
  obtain ⟨u, hu⟩ := unit.exists_left_inv
  have reduced : Covers F (S.erase i) := by
    intro w
    obtain ⟨v, hv, hF⟩ := cover w
    refine ⟨v - (v i * u) • z, ?_, ?_⟩
    · intro j hj
      by_cases h : j = i
      · subst j
        simp [mul_assoc, hu]
      · have hjS : j ∉ S := fun mem => hj (mem_erase.mpr ⟨h, mem⟩)
        simp [z, hx j hjS, hy j hjS, hv j hjS]
    · rw [map_sub, map_smul, zero, smul_zero, sub_zero, hF]
  exact (card_lt_card (erase_ssubset hi)).not_ge (least _ reduced)

private noncomputable def liftBits (t : ℕ) (S : Finset I) (b : S → ZMod 2) :
    I → Word t := by
  classical
  exact fun i => if hi : i ∈ S then (b ⟨i, hi⟩).val else 0

private theorem lift_on (b : S → ZMod 2) (i : S) :
    parity t (liftBits t S b i) = b i := by
  simp [liftBits, i.property]

private theorem lift_off (b : S → ZMod 2) {i : I} (hi : i ∉ S) :
    liftBits t S b i = 0 := by
  simp [liftBits, hi]

private theorem parity_double (u v : Word t) : parity t (u+u+v) = parity t v := by
  rw [map_add, map_add, ← two_mul]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, zero_mul, zero_add]

private theorem parities_identify (cover : Covers F S)
    (least : ∀ T, Covers F T → S.card ≤ T.card)
    {g h : K → Word t} (hg : g ∈ LinearMap.range F) (hh : h ∈ LinearMap.range F)
    {b c : S → ZMod 2}
    (eq : g+g+F (liftBits t S b) = h+h+F (liftBits t S c)) : b = c := by
  obtain ⟨w, rfl⟩ := hg
  obtain ⟨v, rfl⟩ := hh
  obtain ⟨x, hx, ex⟩ := cover w
  obtain ⟨y, hy, ey⟩ := cover v
  have sx : Supported S (x+x+liftBits t S b) := by
    intro i hi
    simp [hx i hi, lift_off b hi]
  have sy : Supported S (y+y+liftBits t S c) := by
    intro i hi
    simp [hy i hi, lift_off c hi]
  have he : F (x+x+liftBits t S b) = F (y+y+liftBits t S c) := by
    simp only [map_add, ex, ey, eq]
  funext i
  have p := same_parity cover least sx sy he i i.property
  simpa only [Pi.add_apply, parity_double, lift_on] using p


private noncomputable def encode (F : (I → Word t) →ₗ[Word t] (K → Word t)) (S : Finset I)
    (x : LinearMap.range F × (S → ZMod 2)) : LinearMap.range F × (K → Fin 2) :=
  (x.1 + x.1 + ⟨F (liftBits t S x.2), LinearMap.mem_range_self F _⟩,
   fun k => top (x.1.val k))

private theorem encode_injective (cover : Covers F S)
    (least : ∀ T, Covers F T → S.card ≤ T.card) :
    Function.Injective (encode F S) := by
  rintro ⟨g, b⟩ ⟨h, c⟩ eq
  have e1 : (g.val+g.val+F (liftBits t S b)) = (h.val+h.val+F (liftBits t S c)) :=
    congrArg (fun v => v.1.val) eq
  have e2 : (fun k => top (g.val k)) = (fun k => top (h.val k)) :=
    congrArg Prod.snd eq
  have bits := parities_identify cover least g.property h.property e1
  subst c
  have dbl := add_right_cancel e1
  have gEq : g = h := by
    apply Subtype.ext
    funext k
    exact double_inj (congrFun dbl k) (congrFun e2 k)
  rw [gEq]

variable [Fintype I] [Fintype K]

/-- At most one input position per output word suffices to span the range.
This also applies to maps whose image has no full-width element. -/
theorem small_cover (F : (I → Word t) →ₗ[Word t] (K → Word t)) :
    ∃ S : Finset I, S.card ≤ Fintype.card K ∧ Covers F S := by
  classical
  have all : Covers F univ := fun x => ⟨x, by simp [Supported], rfl⟩
  let family := univ.filter (Covers F)
  have hn : family.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, all⟩⟩
  obtain ⟨S, hS, least⟩ := exists_min_image family Finset.card hn
  have cover := (mem_filter.mp hS).2
  refine ⟨S, ?_, cover⟩
  have inj := encode_injective cover (fun T ht => least T (mem_filter.mpr ⟨mem_univ T, ht⟩))
  have count := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, ZMod.card, Fintype.card_fin] at count
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_left count Fintype.card_pos)

end TensorCuts.Retrieval

end
