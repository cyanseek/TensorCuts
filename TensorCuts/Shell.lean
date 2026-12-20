module

public import TensorCuts.Induced

/-!
# A regular family of query sets

Choose a shortest lift of each coordinate on a discrete torus.
A midpoint code and a greedy coloring of the left endpoints
realize a finite crossed bank with the specified support.
-/

@[expose] public section

namespace TensorCuts.Induced

open Finset

variable {d B : ℕ}

theorem greedy (hd : 0 < d) (ball : Fin d → Finset (Fin d))
    (self : ∀ i, i ∈ ball i) (symm : ∀ i j, i ∈ ball j → j ∈ ball i)
    (bd : ∀ i, #(ball i) ≤ B) :
    ∃ f : Fin d → Fin B, ∀ i j, i ∈ ball j → f i = f j → i = j := by
  have h (s : Finset (Fin d)) :
      ∃ f : Fin d → Fin B, ∀ i ∈ s, ∀ j ∈ s, i ∈ ball j → f i = f j → i = j := by
    induction s using Finset.induction_on with
    | empty =>
      have hb : 0 < B := (card_pos.mpr ⟨⟨0,hd⟩, self _⟩).trans_le (bd _)
      exact ⟨fun _ => ⟨0,hb⟩, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨f, hf⟩ := ih
      have hsize : #(((ball a).erase a).image f) < #(univ : Finset (Fin B)) := by
        rw [card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt card_image_le ((card_erase_lt_of_mem (self a)).trans_le (bd a))
      obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hsize
      have hdiff (x) (hx : x ∈ s) (hn : x ∈ ball a) : f x ≠ b :=
        fun eq => hb (mem_image.mpr ⟨x, mem_erase.mpr ⟨by rintro rfl; exact ha hx, hn⟩, eq⟩)
      refine ⟨fun x => if x = a then b else f x, ?_⟩
      intro i his j hjs hn he
      rcases mem_insert.mp his with rfl | hi <;> rcases mem_insert.mp hjs with rfl | hj
      · rfl
      · have hj' : j ≠ i := by rintro rfl; exact ha hj
        exact (hdiff j hj (symm _ _ hn) (by simpa [hj'] using he.symm)).elim
      · have hi' : i ≠ j := by rintro rfl; exact ha hi
        exact (hdiff i hi hn (by simpa [hi'] using he)).elim
      · have hi' : i ≠ a := by rintro rfl; exact ha hi
        have hj' : j ≠ a := by rintro rfl; exact ha hj
        exact hf i hi j hj hn (by simpa [hi',hj'] using he)
  obtain ⟨f,hf⟩ := h univ
  exact ⟨f, fun i j => hf i (mem_univ _) j (mem_univ _)⟩

def lift (c : ℕ) (x y : Fin c) : ℤ :=
  if 2 * ((x.val : ℤ) - y.val) > c then (y.val : ℤ) + c
  else if 2 * ((y.val : ℤ) - x.val) > c then (y.val : ℤ) - c
  else y.val

theorem lift_close {c : ℕ} (x y : Fin c) :
    2 * |(x.val : ℤ) - lift c x y| ≤ c := by
  unfold lift
  split_ifs <;> rw [abs_eq_max_neg] <;> omega

theorem lift_dvd {c : ℕ} (x y : Fin c) : (c : ℤ) ∣ lift c x y - y.val := by
  unfold lift
  split_ifs
  · exact ⟨1, by ring⟩
  · exact ⟨-1, by ring⟩
  · simp

theorem lift_inj {c : ℕ} (x : Fin c) : Function.Injective (lift c x) := by
  intro y z h
  unfold lift at h
  split_ifs at h <;> omega

variable {A : Type} [Fintype A] {c : A → ℕ}

abbrev Point (c : A → ℕ) := (a : A) → Fin (c a)

def coord (x : Point c) (a : A) : ℤ := (x a).val

def nearLift (x y : Point c) (a : A) : ℤ := lift (c a) (x a) (y a)

def torus (x y : Point c) := distSq (coord x) (nearLift x y)

theorem min_torus (x y z : Point c) :
    torus x y ≤ distSq (coord x) (nearLift z y) := by
  refine nearest_sum (c := fun a => (c a : ℤ)) (fun a => ?_)
    (fun a => lift_close (x a) (y a)) (fun a => ?_)
  · have := (x a).isLt
    omega
  · have h := dvd_sub (lift_dvd (z a) (y a)) (lift_dvd (x a) (y a))
    simpa [nearLift] using h

def center (x y : Point c) : Point (fun a => 3 * c a) := fun a =>
  ⟨(coord x a + nearLift x y a + (c a : ℤ) / 2).toNat, by
    have h := lift_close (x a) (y a)
    rw [abs_eq_max_neg] at h
    simp only [coord, nearLift]
    omega⟩

omit [Fintype A] in
theorem center_eq {x y x' y' : Point c} (h : center x y = center x' y') (a : A) :
    coord x a + nearLift x y a = coord x' a + nearLift x' y' a := by
  have he := congrArg Fin.val (congrFun h a)
  have h1 := lift_close (x a) (y a)
  have h2 := lift_close (x' a) (y' a)
  rw [abs_eq_max_neg] at h1 h2
  simp only [center, coord, nearLift] at he ⊢
  omega

omit [Fintype A] in
theorem center_inj (x : Point c) : Function.Injective (center x) := by
  intro y y' h
  funext a
  apply lift_inj (x a)
  exact add_left_cancel (center_eq h a)

variable [DecidableEq A]

abbrev Edit (c : A → ℕ) := Option ((a : A) × Fin (c a))

def step (u : Edit c) (y : Point c) : Point c :=
  match u with
  | none => y
  | some ⟨a,v⟩ => Function.update y a v

def diff (x y : Point c) := univ.filter fun a => x a ≠ y a

def ball (x : Point c) (r : ℕ) := univ.filter fun y => #(diff x y) ≤ r

theorem ball_card (x : Point c) (r : ℕ) :
    #(ball x r) ≤ ((∑ a, c a) + 1) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero]
    refine le_trans (card_le_card (t := {x}) ?_) (by simp)
    intro y hy
    have hd : diff x y = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_filter.mp hy).2)
    refine mem_singleton.mpr ?_
    funext a
    by_contra hn
    have ha : a ∈ diff x y := mem_filter.mpr ⟨mem_univ _, Ne.symm hn⟩
    simp [hd] at ha
  | succ r ih =>
    let sets (e : Edit c) := (ball x r).image (step e)
    have hs : ball x (r+1) ⊆ (univ : Finset (Edit c)).biUnion sets := by
      intro y hy
      refine mem_biUnion.mpr ?_
      by_cases he : #(diff x y) ≤ r
      · exact ⟨none, mem_univ _, mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩⟩
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #(diff x y) by omega)
      let z := Function.update y a (x a)
      have hz : diff x z ⊆ (diff x y).erase a := by
        intro b hb
        have hne := (mem_filter.mp hb).2
        have hn : b ≠ a := by rintro rfl; simp [z] at hne
        refine mem_erase.mpr ⟨hn, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        simpa [z, Function.update_of_ne hn] using hne
      have hlt := (card_le_card hz).trans_lt (card_erase_lt_of_mem ha)
      have hh := (mem_filter.mp hy).2
      refine ⟨some ⟨a, y a⟩, mem_univ _, mem_image.mpr ⟨z, mem_filter.mpr
        ⟨mem_univ _, by omega⟩, ?_⟩⟩
      simp [step, z]
    calc
      _ ≤ _ := card_le_card hs
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ : Edit c, ((∑ a, c a) + 1) ^ r :=
        sum_le_sum fun _ _ => card_image_le.trans ih
      _ = _ := by simp [Edit, Fintype.card_sigma, pow_succ, mul_comm]

omit [DecidableEq A] in
theorem diff_le (x y : Point c) :
    (#(diff x y) : ℤ) ≤ distSq (coord x) (coord y) := by
  rw [diff, ← sum_boole]
  refine sum_le_sum fun a _ => ?_
  split
  next h =>
    have hne : coord x a - coord y a ≠ 0 := by
      unfold coord
      omega
    have hp := sq_pos_of_ne_zero hne
    omega
  next => exact sq_nonneg _

omit [DecidableEq A] in
theorem diff_symm (x y : Point c) : diff x y = diff y x := by
  ext a
  simp [diff, ne_comm]

def budget (c : A → ℕ) (r : ℕ) : ℕ :=
  (∏ a, 3 * c a) * ((∑ a, c a) + 1)^r

/-- Greedily color the ordinary Hamming balls on left endpoints.
Combining this color with twice the lifted midpoint gives one global
color for each supported edge. -/
theorem torus_coloring (hd : 0 < d) (x : Fin d ≃ Point c) (lo hi : ℤ) :
    ∃ g : Paint d (budget c (hi - lo).toNat), Strong g ∧
      ∀ i j, g i j ≠ none ↔ lo ≤ torus (x i) (x j) ∧ torus (x i) (x j) ≤ hi := by
  let r := (hi - lo).toNat
  let b := ((∑ a, c a) + 1)^r
  let nb (i : Fin d) := (ball (x i) r).image x.symm
  have hm (i j : Fin d) : i ∈ nb j ↔ #(diff (x j) (x i)) ≤ r := by
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      simpa [ball] using hy
    · intro h
      exact mem_image.mpr ⟨x i, mem_filter.mpr ⟨mem_univ _, h⟩, x.symm_apply_apply i⟩
  have hn : ∀ i, #(nb i) ≤ b := fun i => card_image_le.trans (ball_card (x i) r)
  obtain ⟨f, hf⟩ := greedy hd nb (by intro i; rw [hm]; simp [diff])
    (by intro i j; rw [hm, hm, diff_symm]; exact id) hn
  let T := Point (fun a => 3 * c a) × Fin b
  have hs : Fintype.card T ≤ budget c (hi - lo).toNat := by
    simp [T, Point, Fintype.card_prod, Fintype.card_pi, budget, b, r]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card T ≤
      Fintype.card (Fin (budget c (hi - lo).toNat)) by simpa using hs)
  let good (i j : Fin d) := lo ≤ torus (x i) (x j) ∧ torus (x i) (x j) ≤ hi
  let key (i j : Fin d) : T := (center (x i) (x j), f i)
  classical
  let g : Paint d (budget c (hi - lo).toNat) :=
    fun i j => if good i j then some (e (key i j)) else none
  have hg (i j) : g i j ≠ none ↔ good i j := by simp [g]
  have match_key (i j k l u) (a : g i l = some u) (b' : g k j = some u) :
      center (x i) (x l) = center (x k) (x j) ∧ f i = f k := by
    have h1 : good i l := (hg _ _).mp (by simp [a])
    have h2 : good k j := (hg _ _).mp (by simp [b'])
    have he : e (key i l) = e (key k j) := by
      simpa [g, h1,h2] using a.trans b'.symm
    exact Prod.mk.inj (e.injective he)
  refine ⟨g, shell_strong g (fun i => coord (x i)) (fun i j => nearLift (x i) (x j))
    lo hi ?_ ?_ ?_ ?_, hg⟩
  · intro i j k h
    exact ((hg _ _).mp h).1.trans (min_torus _ _ _)
  · intro i j h
    exact ((hg _ _).mp h).2
  · intro i j k l u a b'
    exact center_eq (match_key i j k l u a b').1
  · intro i j k l u a b' hne
    obtain ⟨he,hf'⟩ := match_key i j k l u a b'
    by_contra! hle
    have h0 := (diff_le (x i) (x k)).trans hle
    have hik : i = k := hf i k ((hm _ _).mpr (by rw [diff_symm]; unfold r; omega)) hf'
    subst k
    exact hne ⟨rfl, (x.injective (center_inj (x i) he)).symm⟩

end TensorCuts.Induced

end
