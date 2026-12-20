module

public import TensorCuts.Checksum

/-!
# Turning support recall into an approximation to identity

The construction adds simultaneously translated score tables with word
coefficients, then applies one checksum. Both choices are independent of
the query. Use the same unsigned readout at every position.
-/

@[expose] public section

namespace TensorCuts.Shortlist

open Finset TensorCuts.Retrieval

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {t : ℕ}

abbrev Table (G : Type) (t : ℕ) := G → G → Word t

def hits (a : Table G t) := univ.filter fun x => a x x ≠ 0

def wrong (a : Table G t) := univ.filter fun z : G × G => z.1 ≠ z.2 ∧ a z.1 z.2 ≠ 0

def shifted (a : Table G t) (T : Finset G) (c : T → Word t) (x y : G) :=
  mix c fun i => a (x+i.val) (y+i.val)

theorem wrong_count (a : Table G t) (T : Finset G) (c : T → Word t) :
    (wrong (shifted a T c)).card ≤ T.card * (wrong a).card := by
  let S (i : G) := (wrong a).image fun z : G × G => (z.1-i,z.2-i)
  have hs : wrong (shifted a T c) ⊆ T.biUnion S := by
    rintro ⟨x,y⟩ h
    obtain ⟨hne,hn⟩ := (mem_filter.mp h).2
    have hi : ∃ i : T, a (x+i.val) (y+i.val) ≠ 0 := by
      by_contra! bad
      exact hn (by simp [shifted,mix,bad])
    obtain ⟨i,hi⟩ := hi
    refine mem_biUnion.mpr ⟨i,i.property,mem_image.mpr ⟨(x+i.val,y+i.val),?_,?_⟩⟩
    · exact mem_filter.mpr ⟨mem_univ _,by simpa using And.intro hne hi⟩
    · simp
  calc
    _ ≤ (T.biUnion S).card := card_le_card hs
    _ ≤ ∑ i ∈ T, (S i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ T, (wrong a).card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp

theorem cover_mix (a : Table G t) {r : ℕ} (hr : Fintype.card G ≤ r*(hits a).card) :
    ∃ (T : Finset G) (c : T → Word t), T.card ≤ r ∧
      Fintype.card G * scale t ^ 2 ≤ 4 * ∑ x, gain (shifted a T c x x) := by
  obtain ⟨T,ht,hc⟩ := half_cover (hits a) hr
  let g (x : G) (i : T) := a (x+i.val) (x+i.val)
  have hm : ∀ x ∈ covered (hits a) T, ∃ i, g x i ≠ 0 := by
    intro x hx
    obtain ⟨i,hi,hy⟩ := (mem_filter.mp hx).2
    exact ⟨⟨i,hi⟩,(mem_filter.mp hy).2⟩
  obtain ⟨c,hg⟩ := many_hits g (covered (hits a) T) hm
  refine ⟨T,c,ht,?_⟩
  change _ ≤ 4 * ∑ x, gain (mix c (g x))
  linarith only [Nat.mul_le_mul_right (scale t ^ 2) hc,hg]

def diagLoss (a : Table G t) :=
  ∑ x, ((a x x).val-scale t + (scale t-(a x x).val))^2

def offLoss (a : Table G t) := ∑ z ∈ wrong a, (a z.1 z.2).val^2

omit [AddCommGroup G] [DecidableEq G] in
theorem diag_bound (a : Table G t) (ha : Fintype.card G * scale t ^ 2 ≤ 4 * ∑ x, gain (a x x)) :
    4 * diagLoss a ≤ 3 * (Fintype.card G * scale t ^ 2) := by
  have h : (∑ x, gain (a x x)) + diagLoss a = Fintype.card G * scale t ^ 2 := by
    unfold diagLoss
    rw [← sum_add_distrib]
    simp [loss_identity]
  omega

omit [AddCommGroup G] in
theorem off_bound (a : Table G t) (h : 32 * (wrong a).card ≤ Fintype.card G) :
    8 * offLoss a ≤ Fintype.card G * scale t ^ 2 := by
  have hb : offLoss a ≤ (wrong a).card * (2*scale t)^2 := by
    unfold offLoss
    simpa using sum_le_sum (s := wrong a) (fun z _ =>
      Nat.pow_le_pow_left (word_lt (a z.1 z.2)).le 2)
  linarith only [hb, Nat.mul_le_mul_right (scale t ^ 2) h]

variable {I A K : Type} [Fintype I] [DecidableEq I] [AddCommGroup A] [Fintype A]
  [DecidableEq A] [AddCommGroup K] [Fintype K] [DecidableEq K]

def filterScore (a : Table (I → A) t) (h : I → A → K) : Table (I → A) t :=
  fun x y => if check h x = check h y then a x y else 0

omit [Fintype A] [AddCommGroup A] [Fintype K] [DecidableEq I] [DecidableEq A] in
theorem filter_diag (a : Table (I → A) t) (h : I → A → K) (x : I → A) :
    filterScore a h x x = a x x := by simp [filterScore]

omit [AddCommGroup A] [Fintype K] in
theorem filter_wrong (a : Table (I → A) t) (h : I → A → K) :
    wrong (filterScore a h) = (wrong a).filter fun e => check h e.1 = check h e.2 := by
  ext z
  by_cases he : check h z.1 = check h z.2 <;> simp [wrong,filterScore,he]

theorem shortlist_reduction (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K]
    (a : Table (I → A) t) {r : ℕ} (hr : Fintype.card (I → A) ≤ r * (hits a).card)
    (hk : 32 * r * (wrong a).card ≤ Fintype.card K * Fintype.card (I → A)) :
    ∃ (T : Finset (I → A)) (c : T → Word t) (h : I → A → K),
      T.card ≤ r ∧
      8 * (diagLoss (filterScore (shifted a T c) h) + offLoss (filterScore (shifted a T c) h)) ≤
        7 * (Fintype.card (I → A) * scale t ^ 2) := by
  obtain ⟨T,c,ht,hg⟩ := cover_mix a hr
  let b := shifted a T c
  have hs : ∀ e ∈ wrong b, e.1 ≠ e.2 := fun _ he => (mem_filter.mp he).2.1
  obtain ⟨h,hh⟩ := few_collisions K (wrong b) hs
  rw [← filter_wrong] at hh
  have hw : (wrong b).card ≤ r*(wrong a).card :=
    (wrong_count a T c).trans (Nat.mul_le_mul_right _ ht)
  have hw' : 32 * (wrong (filterScore b h)).card ≤ Fintype.card (I → A) := by
    apply le_of_mul_le_mul_left _ (Fintype.card_pos (α := K))
    linarith only [hw,hh,hk]
  have hd := diag_bound (filterScore b h) (by simp only [filter_diag]; exact hg)
  have ho := off_bound _ hw'
  refine ⟨T,c,h,ht,?_⟩
  change 8 * (diagLoss (filterScore b h) + offLoss (filterScore b h)) ≤ _
  omega

end TensorCuts.Shortlist
