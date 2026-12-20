module

public import TensorCuts.Polynomial

/-!
# Limits with an arbitrary side message

The side message may depend on the entire input. Exact recovery of the
whole table is a list-decoding problem on the still-uniform hidden tuple.
-/
@[expose] public section

namespace TensorCuts.Retrieval

open Finset

variable {I K B : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype B] {t : ℕ}

/-- A list of |B| possible outputs succeeds on at most |B| hidden
tuples per fixed state, with multiplicities handled by translation. -/
theorem linear_list (F : (I → Word t) →ₗ[Word t] (K → Word t))
    (side : (I → Word t) → B) (read : (K → Word t) → B → I → Word t) :
    (Fintype.card (Word t))^(Fintype.card I - Fintype.card K) *
      (∑ x, if x = read (F x) (side x) then 1 else 0) ≤
      Fintype.card (I → Word t) * Fintype.card B := by
  classical
  obtain ⟨S, small, cover⟩ := small_cover F
  let V := {i // i ∉ S} → Word t
  let showAt (z : K → Word t) (b : B) : V := fun i => read z b i.val
  let score (z : K → Word t) (v : V) := ∑ b, if v = showAt z b then (1 : ℕ) else 0
  have count (z : K → Word t) : ∑ v, score z v = Fintype.card B := by
    unfold score
    rw [sum_comm]
    simp
  have success (x : I → Word t) :
      (if x = read (F x) (side x) then 1 else 0) ≤ score (F x) (fun i => x i.val) := by
    split
    next h =>
      let v : V := fun i => x i.val
      have ev : v = showAt (F x) (side x) := funext fun i => congrFun h i.val
      have inc := single_le_sum
        (f := fun b => if v = showAt (F x) b then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ (side x))
      rw [ite_eq_left ev] at inc
      exact inc
    next => exact Nat.zero_le _
  have sz : Fintype.card (Word t)^(Fintype.card I - Fintype.card K) ≤
      Fintype.card V := by
    unfold V
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le_sub_left small _)
  refine (Nat.mul_le_mul sz (sum_le_sum (fun x _ => success x))).trans ?_
  rw [uniform_hidden cover score]
  exact le_of_eq ((sum_congr rfl (fun x _ => count (F x))).trans (by simp))

/-- An arbitrary auxiliary encoder improves whole-table success by at
most the size of its message alphabet, up to probability one. -/
theorem polynomial_list (expr : K → Expr I) (a : I → ℤ) {L : ℤ}
    (stride : (L : Word t) = 0)
    (side : (I → Word t) → B) (read : (K → ℤ) → B → I → Word t) :
    Fintype.card (Word t)^(Fintype.card I - Fintype.card K) *
      (∑ x, if x = read (cache expr a L x) (side x) then 1 else 0) ≤
      Fintype.card (I → Word t) * Fintype.card B := by
  simp_rw [cache_factor expr a stride]
  exact linear_list (slopes t expr a) side (fun z => read (expand expr a L z))

/-- Necessary side-alphabet size for exact full recovery. -/
theorem required_side (expr : K → Expr I) (a : I → ℤ) {L : ℤ}
    (stride : (L : Word t) = 0)
    (side : (I → Word t) → B) (read : (K → ℤ) → B → I → Word t)
    (exactRead : ∀ x, read (cache expr a L x) (side x) = x) :
    Fintype.card (Word t)^(Fintype.card I - Fintype.card K) ≤ Fintype.card B := by
  have bd := polynomial_list expr a stride side read
  simp only [exactRead, ite_true, sum_const, card_univ, smul_eq_mul, mul_one] at bd
  rw [mul_comm] at bd
  exact Nat.le_of_mul_le_mul_left bd Fintype.card_pos


/-- On hidden words, the polynomial cache gives no advantage over a
fixed list of |B| response strategies. A strategy can contain answers
to every prospective query. The encoder must choose its index before
learning the query. The score may already assume perfect answers in S. -/
theorem fixed_codebook {Y : Type} (expr : K → Expr I) (a : I → ℤ) {L : ℤ}
    (stride : (L : Word t) = 0) :
    ∃ S : Finset I, S.card ≤ Fintype.card K ∧
      ∀ (side : (I → Word t) → B) (read : (K → ℤ) → B → Y)
        (score : ({i // i ∉ S} → Word t) → Y → ℕ),
      ∃ (book : B → Y) (index : ({i // i ∉ S} → Word t) → B),
        Fintype.card ({i // i ∉ S} → Word t) *
          (∑ x, score (fun i => x i.val) (read (cache expr a L x) (side x))) ≤
        Fintype.card (I → Word t) * ∑ v, score v (book (index v)) := by
  let F := slopes t expr a
  obtain ⟨S, small, cover⟩ := small_cover F
  refine ⟨S, small, ?_⟩
  intro side read score
  let V := {i // i ∉ S} → Word t
  let _ : Nonempty B := ⟨side 0⟩
  let eval (z : K → Word t) (v : V) (b : B) := score v (read (expand expr a L z) b)
  choose pick _ optimal using fun z v => exists_max_image univ (eval z v) univ_nonempty
  let gain (z : K → Word t) (v : V) := eval z v (pick z v)
  obtain ⟨y, _, greatest⟩ :=
    exists_max_image univ (fun x => ∑ v, gain (F x) v) univ_nonempty
  refine ⟨read (expand expr a L (F y)), pick (F y), ?_⟩
  have best (x : I → Word t) :
      score (fun i => x i.val) (read (cache expr a L x) (side x)) ≤
        gain (F x) (fun i => x i.val) := by
    rw [cache_factor expr a stride]
    exact optimal (F x) (fun i => x i.val) (side x) (mem_univ _)
  refine (Nat.mul_le_mul_left _ (sum_le_sum (fun x _ => best x))).trans ?_
  rw [uniform_hidden cover gain]
  refine (sum_le_sum (s := univ) (fun x hx => greatest x hx)).trans_eq ?_
  rw [sum_const, card_univ, smul_eq_mul]

end TensorCuts.Retrieval

end
