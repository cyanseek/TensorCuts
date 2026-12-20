module

public import TensorCuts.Routing

/-!
# A simultaneous greedy optimum

For a wire from s to d, move the highest available token in (d,s]
to level d. This maximizes every prefix capacity at once. A later
wire of the same block will never pick that token again.
-/

@[expose] public section

namespace TensorCuts.Routing

open Finset

variable {I A : Type} [Fintype I]

private theorem sublevel (p : I → ℕ) {h k : ℕ} (le : h ≤ k) :
    (univ.filter fun i => p i ≤ h) ⊆ univ.filter (fun i => p i ≤ k) := by
  exact fun _ hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans le⟩

private theorem unchanged (p : I → ℕ) (w : Wire) (none : ∀ i, p i ≤ w.src → p i ≤ w.dst) :
    profile p = step (profile p) w := by
  funext h
  rw [step]
  split
  next a =>
    have eq : (univ.filter fun i => p i ≤ h) = univ.filter (fun i => p i ≤ w.src) := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun he => he.trans a.2.le, fun he => (none i he).trans a.1⟩
    unfold profile
    rw [eq, min_eq_right (by omega)]
  next => rfl

private theorem moved [DecidableEq I] (p : I → ℕ) (w : Wire) (i : I)
    (hit : w.dst < p i ∧ p i ≤ w.src)
    (best : ∀ j, p j ≤ w.src → p j ≤ p i) :
    profile (Function.update p i w.dst) = step (profile p) w := by
  funext h
  let H := fun n => univ.filter (fun j => p j ≤ n)
  let K := univ.filter (fun j => Function.update p i w.dst j ≤ h)
  have same (j : I) (ne : j ≠ i) : j ∈ K ↔ j ∈ H h := by
    simp [K, H, Function.update_of_ne ne]
  change K.card = _
  rw [step]
  by_cases a : w.dst ≤ h ∧ h < p i
  · have eq : K = insert i (H h) := by
      ext j
      by_cases e : j = i
      · subst j
        simp [K, a.1]
      · simp [e, same j e]
    have notin : i ∉ H h := by simp [H, not_le.mpr a.2]
    have sub : insert i (H h) ⊆ H w.src :=
      insert_subset (by simp [H, hit.2]) (sublevel p (by omega))
    have bound := card_le_card sub
    rw [eq, ite_eq_left (by omega)]
    rw [card_insert_of_notMem notin] at bound ⊢
    exact (min_eq_left bound).symm
  · have eq : K = H h := by
      ext j
      by_cases e : j = i
      · subst j
        simp only [K, H, mem_filter, mem_univ, true_and, Function.update_self]
        omega
      · exact same j e
    rw [eq]
    split
    next b =>
      have hle : H w.src ⊆ H h := by
        intro j hj
        have := best j (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hEq : H h = H w.src := Subset.antisymm (sublevel p b.2.le) hle
      change (H h).card = min ((H h).card + 1) (H w.src).card
      rw [hEq, min_eq_right (by omega)]
    next => rfl


omit [Fintype I] in
private theorem keep_view (p : I → ℕ) (w : Wire) (a : A) :
    (initial A p).add w.dst (fun _ => a) = initial A p := by
  apply View.ext
  funext h x y
  exact propext ⟨fun e => e.1, fun e => ⟨e, fun _ => rfl⟩⟩

omit [Fintype I] in
private theorem move_view [DecidableEq I] (A : Type) (p : I → ℕ) (w : Wire) (i : I)
    (lo : w.dst ≤ p i) :
    (initial A p).add w.dst (fun x => x i) = initial A (Function.update p i w.dst) := by
  apply View.ext
  funext h x y
  apply propext
  constructor
  · intro e j hj
    by_cases ne : j = i
    · subst j
      rw [Function.update_self] at hj
      exact e.2 hj
    · rw [Function.update_of_ne ne] at hj
      exact e.1 _ hj
  · intro e
    refine ⟨?_, fun hd => e i (by simpa using hd)⟩
    intro j hj
    apply e
    by_cases ne : j = i
    · subst j
      simpa using lo.trans hj
    · simpa [ne] using hj

private theorem choose_one [Nonempty A] (base p : I → ℕ) (w : Wire)
    (fresh : ∀ i, w.dst < p i → p i = base i) :
    ∃ (f : (I → A) → A) (q : I → ℕ), sees (initial A base) w.src f ∧
      (initial A p).add w.dst f = initial A q ∧ profile q = step (profile p) w ∧
      ∀ i, w.dst < q i → q i = base i := by
  classical
  let S := univ.filter fun i => w.dst < p i ∧ p i ≤ w.src
  by_cases live : S.Nonempty
  · obtain ⟨i, hi, largest⟩ := exists_max_image S p live
    have hit := (mem_filter.mp hi).2
    have le : base i ≤ w.src := (fresh i hit.1).symm.le.trans hit.2
    refine ⟨fun x => x i, Function.update p i w.dst, fun _ _ eq => eq i le,
      move_view A p w i hit.1.le, moved p w i hit ?_, ?_⟩
    · intro j hj
      by_cases hj' : w.dst < p j
      · exact largest j (mem_filter.mpr ⟨mem_univ _, hj', hj⟩)
      · omega
    · intro j hj
      have ne : j ≠ i := by
        intro he
        subst j
        simp at hj
      rw [Function.update_of_ne ne] at hj ⊢
      exact fresh j hj
  · obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨fun _ => a, p, fun _ _ _ => rfl, keep_view p w a, unchanged p w ?_, fresh⟩
    intro i hi
    exact le_of_not_gt (fun h => live ⟨i, mem_filter.mpr ⟨mem_univ _, h, hi⟩⟩)


theorem greedy_block (A : Type) [Nonempty A] {b : List Wire} (sorted : Ordered b)
    (base p : I → ℕ)
    (fresh : ∀ w ∈ b, ∀ i, w.dst < p i → p i = base i) :
    ∃ q, Block A (initial A base) b (initial A p) (initial A q) ∧
      profile q = b.foldl step (profile p) := by
  induction b generalizing p with
  | nil => exact ⟨p, .nil _, rfl⟩
  | cons w ws ih =>
    obtain ⟨hw, ord⟩ := List.pairwise_cons.mp sorted
    obtain ⟨f, q, legal, eq, count, untouched⟩ := choose_one (A := A) base p w
      (fresh w (by simp))
    obtain ⟨r, tail, size⟩ := ih ord q (fun u hu i hi => untouched i ((hw u hu).trans_lt hi))
    refine ⟨r, .cons f legal (by rw [eq]; exact tail), ?_⟩
    rw [List.foldl_cons, size, count]

/-- One program realizes the entire capacity profile. -/
theorem greedy_schedule (A : Type) [Nonempty A] (p : I → ℕ) {bs : List (List Wire)}
    (ordered : ∀ b ∈ bs, Ordered b) :
    ∃ q, Runs A bs (initial A p) (initial A q) ∧ profile q = capacity p bs := by
  induction bs generalizing p with
  | nil => exact ⟨p, .nil _, rfl⟩
  | cons b bs ih =>
    obtain ⟨r, first, count⟩ :=
      greedy_block A (ordered b (by simp)) p p (fun _ _ _ _ => rfl)
    obtain ⟨q, rest, size⟩ := ih r (fun c hc => ordered c (List.mem_cons_of_mem _ hc))
    refine ⟨q, .cons first rest, ?_⟩
    unfold capacity at *
    rw [List.flatten_cons, List.foldl_append, size, count]


/-- Revealed coordinates are copied. The others get one fixed guess. -/
theorem direct_reader (A : Type) [Nonempty A] [Fintype A] [DecidableEq A]
    [DecidableEq I] (p : I → ℕ) (h : ℕ) :
    ∃ read : (I → A) → I → A, sees (initial A p) h read ∧
      Fintype.card A ^ profile p h ≤ hits read := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let S := univ.filter fun i => p i ≤ h
  let expand (z : S → A) (i : I) := if e : i ∈ S then z ⟨i, e⟩ else a
  have restore (z : S → A) (i : S) : expand z i = z i := by simp [expand, i.property]
  let read (x : I → A) := expand fun i => x i
  refine ⟨read, ?_, ?_⟩
  · intro x y e
    exact congrArg expand (funext fun i => e i (mem_filter.mp i.property).2)
  · let G := univ.filter fun x => read x = x
    have correct (z : S → A) : expand z ∈ G := by
      exact mem_filter.mpr ⟨mem_univ _, congrArg expand (funext (restore z))⟩
    let emb : (S → A) → G := fun z => ⟨expand z, correct z⟩
    have inj : Function.Injective emb := by
      intro u v eq
      have e : expand u = expand v := congrArg Subtype.val eq
      funext i
      exact (restore u i).symm.trans ((congrFun e i).trans (restore v i))
    have bound := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at bound
    exact bound

/-- The optimal number of correct input tables is exactly |A|^capacity.
Use a final block with each writable slot routed to level zero.
Extra unrestricted symbols can use the maximum input level as source. -/
theorem optimal [DecidableEq I] (A : Type) [Nonempty A] [Fintype A] [DecidableEq A]
    (p : I → ℕ) {bs : List (List Wire)} (ordered : ∀ b ∈ bs, Ordered b) (h : ℕ) :
    ∃ (V : View (I → A)) (read : (I → A) → I → A),
      Runs A bs (initial A p) V ∧ sees V h read ∧
      hits read = Fintype.card A ^ capacity p bs h := by
  obtain ⟨q, program, cap⟩ := greedy_schedule A p ordered
  obtain ⟨read, decoder, bound⟩ := direct_reader A q h
  rw [cap] at bound
  exact ⟨_, read, program, decoder, le_antisymm (success_le program decoder) bound⟩

end TensorCuts.Routing

end
