module

public import TensorCuts.Mixed

/-!
# Trading off shift count, total distance and side bits

A lossless program is defined by its behavior on every input.
The answer includes an arbitrary side message computed after
the shifts. All its bits can inspect the full input.
-/

@[expose] public section

namespace TensorCuts.Routing

open Finset

variable {I : Type}

def Lossless (p : I → ℕ) (bs : List (List Wire)) : Prop :=
  ∃ V, Runs Bool bs (initial Bool p) V ∧ sees V 0 id

theorem lossless_iff [Fintype I] (p : I → ℕ) (bs : List (List Wire))
    (ord : ∀ b ∈ bs, Ordered b) :
    Lossless p bs ↔ Fintype.card I ≤ capacity p bs 0 := by
  classical
  constructor
  · rintro ⟨V, program, decoder⟩
    have bound := success_le program decoder
    simp only [hits, id_eq, filter_true, card_univ, Fintype.card_fun,
      Fintype.card_bool] at bound
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
  · intro enough
    obtain ⟨V, read, run, dec, exactCount⟩ := optimal Bool p ord 0
    have all : (univ.filter fun x => read x = x) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      change Fintype.card (I → Bool) ≤ hits read
      rw [exactCount, Fintype.card_fun]
      exact Nat.pow_le_pow_right Fintype.card_pos enough
    have eq : read = id := funext fun x => filter_eq_self.mp all x (mem_univ _)
    rw [eq] at dec
    exact ⟨V, run, dec⟩

def side (B k : ℕ) := List.replicate k (Wire.mk B 0)

theorem side_ordered (B k : ℕ) : Ordered (side B k) :=
  List.pairwise_replicate.mpr (Or.inr le_rfl)

private theorem top_constant (B : ℕ) {b : List Wire} (v : ℕ → ℕ)
    (bound : ∀ w ∈ b, w.src ≤ B) :
    b.foldl step v B = v B := by
  induction b generalizing v with
  | nil => rfl
  | cons w b ih =>
    have := bound w (by simp)
    rw [List.foldl_cons, ih _ (fun z hz => bound z (by simp [hz])), step,
      ite_eq_right (by omega)]

private theorem side_eval (B k : ℕ) {v : ℕ → ℕ} (mono : Monotone v) :
    (side B k).foldl step v 0 = min (v B) (v 0 + k) := by
  induction k generalizing v with
  | zero => exact (min_eq_right (mono (Nat.zero_le B))).symm
  | succ k ih =>
    unfold side at ih
    change (List.replicate (k+1) (Wire.mk B 0)).foldl step v 0 = _
    rw [List.replicate_succ, List.foldl_cons, ih (step_mono mono _)]
    simp only [step]
    by_cases hb : B = 0
    · subst B
      simp
    · split_ifs <;> omega

theorem capacity_side [Fintype I] (p : I → ℕ) {bs : List (List Wire)} (B k : ℕ)
    (high : ∀ i, p i ≤ B) (bound : ∀ w ∈ bs.flatten, w.src ≤ B) :
    capacity p (bs ++ [side B k]) 0 = min (Fintype.card I) (capacity p bs 0 + k) := by
  have size : profile p B = Fintype.card I := by
    rw [profile, filter_eq_self.mpr (fun i _ => high i), card_univ]
  unfold capacity
  rw [List.flatten_append, List.foldl_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, side_eval B k (fold_mono (profile_mono _) _),
    top_constant B _ bound, size]


theorem pack_bound (B m : ℕ) (ds : List ℕ) :
    ∀ w ∈ (pack B m ds).flatten, w.src ≤ B := by
  intro w hw
  obtain ⟨b, hb, mem⟩ := List.mem_flatten.mp hw
  rcases List.mem_append.mp hb with left | right
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp left
    exact shift_ok B d w mem
  · rw [List.mem_singleton.mp right] at mem
    exact store_ok B m w mem

def Perfect (l t n m k : ℕ) (ds : List ℕ) : Prop :=
  Lossless (fields l n t) (pack (l+t) m ds ++ [side (l+t) k])

theorem perfect_iff (l t n m k : ℕ) (ds : List ℕ) :
    Perfect l t n m k ds ↔
      n*t ≤ m*(l+t)+k ∧ n*t ≤ m*t + k + (ds.map (gain (l+t) t)).sum := by
  have ord : ∀ b ∈ pack (l+t) m ds ++ [side (l+t) k], Ordered b := by
    intro b hb
    rcases List.mem_append.mp hb with left | right
    · exact ordered_pack _ _ _ b left
    · rw [List.mem_singleton.mp right]
      exact side_ordered _ _
  have high : ∀ i, fields l n t i ≤ l+t := by
    intro i
    unfold fields
    omega
  have formula := mixed_capacity l t n m ds
  unfold retained at formula
  rw [Perfect, lossless_iff _ _ ord, capacity_side _ _ _ high (pack_bound _ _ _), formula,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega


private theorem gain_sum (l t : ℕ) (ds : List ℕ) :
    (ds.map (gain (l+t) t)).sum ≤ ds.sum ∧
    (ds.map (gain (l+t) t)).sum ≤ ds.length * min t l := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hi : gain (l+t) t d ≤ min t l := by unfold gain; omega
    have hd : gain (l+t) t d ≤ d := by unfold gain; omega
    rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Pack the required distance into s shifts, each as productive as
its distance. An unused slot can be filled by a zero shift. -/
private theorem chunks (l t s : ℕ) {D : ℕ} (small : D ≤ s * min t l) :
    ∃ ds : List ℕ, ds.length = s ∧ ds.sum = D ∧ (∀ d ∈ ds, d ≤ l+t) ∧
      (ds.map (gain (l+t) t)).sum = D := by
  induction s generalizing D with
  | zero =>
    simp at small
    exact ⟨[], by simp [small]⟩
  | succ s ih =>
    rw [Nat.succ_mul] at small
    let d := min D (min t l)
    have hit : gain (l+t) t d = d := by unfold gain d; omega
    have db : d ≤ l+t := by unfold d; omega
    have e : d+(D-d) = D := by unfold d; omega
    obtain ⟨ds, len, sum, ok, paid⟩ :=
      ih (D := D-d) (by unfold d; omega)
    refine ⟨d :: ds, by simp [len], by simp [sum, e], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | tail
      · exact db
      · exact ok x tail
    · rw [List.map_cons, List.sum_cons, hit, paid, e]

/-- A joint criterion for a lossless encoder within *both* limits.
s counts instructions and L counts total distance. k is the number
of unrestricted side bits. -/
theorem shift_budget (l t n m k s L : ℕ) :
    (∃ ds : List ℕ, ds.length ≤ s ∧ ds.sum ≤ L ∧ (∀ d ∈ ds, d ≤ l+t) ∧
      Perfect l t n m k ds) ↔
    n*t ≤ m*(l+t) + k ∧ n*t ≤ m*t + k + L ∧ n*t ≤ m*t + k + s * min t l := by
  constructor
  · rintro ⟨ds, len, dist, _, perfect⟩
    obtain ⟨raw, effective⟩ := (perfect_iff _ _ _ _ _ _).mp perfect
    obtain ⟨a, b⟩ := gain_sum l t ds
    have c := b.trans (Nat.mul_le_mul_right _ len)
    exact ⟨raw, by omega, by omega⟩
  · rintro ⟨raw, dist, count⟩
    obtain ⟨ds, len, sum, ok, full⟩ := chunks l t s (D := n*t-(m*t+k)) (by omega)
    refine ⟨ds, len.le, by omega, ok, ?_⟩
    exact (perfect_iff _ _ _ _ _ _).mpr ⟨raw, by omega⟩

/-- Both limits are sharp even with unrestricted prefix computation. -/
theorem byte_budget (s L : ℕ) :
    (∃ ds : List ℕ, ds.length ≤ s ∧ ds.sum ≤ L ∧ (∀ d ∈ ds, d ≤ 8) ∧
      Perfect 4 4 8 4 0 ds) ↔ 4 ≤ s ∧ 16 ≤ L := by
  change (∃ ds : List ℕ, ds.length ≤ s ∧ ds.sum ≤ L ∧ (∀ d ∈ ds, d ≤ 4+4) ∧
      Perfect 4 4 8 4 0 ds) ↔ _
  rw [shift_budget, min_self]
  omega

end TensorCuts.Routing

end
