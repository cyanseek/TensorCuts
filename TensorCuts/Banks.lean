module

public import TensorCuts.Fold

/-!
# Two-bank fixed-grid compilation

Construct four functions of two address labels. Widths are enforced by
their finite channel types. The rearrangement of the original terms is
independent of the queried labels.
-/

@[expose] public section

namespace TensorCuts.Fold

open Finset

variable {R m v r s d n H M : ℕ}

/-- A grouping independent of the input and output addresses. -/
structure Groups (R m n : ℕ) where
  terms : Fin m → List (Fin R)
  size : ∀ u, (terms u).length ≤ n + 1
  count : ∑ u, (terms u).length = R
  sum_eq : ∀ f : Fin R → ℤ, ∑ u, ((terms u).map f).sum = ∑ i, f i

theorem groups_exist (h : R ≤ m * (n + 1)) : Nonempty (Groups R m n) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin R) ≤
      Fintype.card (Fin m × Fin (n + 1)) by simpa [Fintype.card_prod] using h)
  let f (a : Fin R) := (e a).1
  let S (u : Fin m) := univ.filter (fun a => f a = u)
  refine ⟨fun u => (S u).toList, ?_, ?_, ?_⟩
  · intro u
    rw [Finset.length_toList]
    have h0 : #(S u) ≤ #(univ : Finset (Fin (n+1))) := by
      refine card_le_card_of_injOn (fun a => (e a).2) (by intro a _; simp) ?_
      intro a ha b hb h2
      have h1 := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      exact e.injective (Prod.ext h1 h2)
    simpa using h0
  · simp only [Finset.length_toList]
    simpa [S] using sum_card_fiberwise_eq_card_filter univ univ f
  · intro g
    refine Eq.trans ?_ (sum_fiberwise univ f g)
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← List.sum_toFinset g (S u).nodup_toList, Finset.toList_toFinset]

def pairs (xs : List (Fin R)) (a b : Fin R → ℤ) : Signed :=
  xs.map fun i => (a i, b i)

theorem pair_dot (xs : List (Fin R)) (a b : Fin R → ℤ) :
    signedDot (pairs xs a b) = (xs.map fun i => a i * b i).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [signedDot, pairs] at ih ⊢; exact ih

def lhs (H M : ℕ) (xs : List (Fin R)) (a : Fin R → ℤ) : ℕ :=
  left H (reduce M (pairs xs a (fun _ => 0)))

def rhs (H M n : ℕ) (xs : List (Fin R)) (b : Fin R → ℤ) : ℕ :=
  right H n (reduce M (pairs xs (fun _ => 0) b))

theorem pair_left (xs : List (Fin R)) (a b : Fin R → ℤ) :
    left H (reduce M (pairs xs a b)) = lhs H M xs a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs, reduce, lhs, List.map_cons, left] at ih ⊢
    rw [ih]

theorem pair_right (xs : List (Fin R)) (a b : Fin R → ℤ) :
    right H n (reduce M (pairs xs a b)) = rhs H M n xs b := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs, reduce, rhs, List.map_cons, right] at ih ⊢
    rw [ih]

/-- Compile a pair of groups at arbitrary local factor values. -/
theorem two_groups (hH : 1 < H) (hM : M ∣ H)
    (P : Groups r m n) (Q : Groups s v n) (a b : Fin r → ℤ) (c f : Fin s → ℤ)
    {y : ℕ} (hy : y < M)
    (hc : (∑ i, a i * b i) + (∑ j, c j * f j) ≡ (y : ℤ) [ZMOD (M : ℤ)])
    (hr : (r + s) * (M - 1) ^ 2 < H - 1) :
    ∃ t : ℕ,
      ((∑ u, lhs H M (P.terms u) a * rhs H M n (P.terms u) b) +
       (∑ w, lhs H M (Q.terms w) c * rhs H M n (Q.terms w) f)) % (M * H ^ n) =
          y * H ^ n + t ∧ t < H ^ n ∧
            (H - 1) * t ≤ (r + s) * (M - 1) ^ 2 * H ^ n := by
  let g : Fin m ⊕ Fin v → Signed := Sum.elim
    (fun u => pairs (P.terms u) a b) (fun w => pairs (Q.terms w) c f)
  have hlen : ∀ i, (g i).length ≤ n + 1 := by
    rintro (i|i)
    · simpa [g, pairs] using P.size i
    · simpa [g, pairs] using Q.size i
  have hcount : ∑ i, (g i).length = r + s := by
    simp only [Fintype.sum_sum_type, g, Sum.elim_inl, Sum.elim_inr, pairs, List.length_map,
      P.count, Q.count]
  have hdot : (∑ i, signedDot (g i)) ≡ (y : ℤ) [ZMOD (M : ℤ)] := by
    simpa only [Fintype.sum_sum_type, g, Sum.elim_inl, Sum.elim_inr, pair_dot,
      P.sum_eq, Q.sum_eq] using hc
  have out := signed_decode hH hM hlen hy hdot (by rw [hcount]; exact hr)
  rw [hcount] at out
  simpa only [raw, Fintype.sum_sum_type, g, Sum.elim_inl, Sum.elim_inr,
    pair_left, pair_right] using out

abbrev Bank (d r : ℕ) (T : Type) := Fin d → Fin d → Fin r → T

def score {T : Type} [CommSemiring T] (A B : Bank d r T) (C D : Bank d s T)
    (i j k l : Fin d) : T :=
  (∑ u, A i j u * B k l u) + (∑ w, C i l w * D j k w)

/-- Every signed decomposition modulo M becomes a narrow pair of banks
with a single, target-independent readout. Both pairings are fixed. -/
theorem compile (hH : 1 < H) (hM : M ∣ H)
    (hm : r ≤ m * (n + 1)) (hv : s ≤ v * (n + 1))
    (A B : Bank d r ℤ) (C D : Bank d s ℤ) (Y : Fin d → Fin d → Fin d → Fin d → ℕ)
    (hy : ∀ i j k l, Y i j k l < M)
    (hc : ∀ i j k l, score A B C D i j k l ≡ (Y i j k l : ℤ) [ZMOD (M : ℤ)])
    (hr : (r + s) * (M - 1) ^ 2 < H - 1) :
    ∃ (A' B' : Bank d m ℕ) (C' D' : Bank d v ℕ) (e : Fin d → Fin d → Fin d → Fin d → ℕ),
      ∀ i j k l, score A' B' C' D' i j k l % (M * H ^ n) =
        Y i j k l * H ^ n + e i j k l ∧ e i j k l < H ^ n ∧
          (H - 1) * e i j k l ≤ (r + s) * (M - 1) ^ 2 * H ^ n := by
  obtain ⟨P⟩ := groups_exist hm
  obtain ⟨Q⟩ := groups_exist hv
  choose e he using fun i j k l => two_groups hH hM P Q
    (A i j) (B k l) (C i l) (D j k) (hy i j k l) (hc i j k l) hr
  exact ⟨fun i j u => lhs H M (P.terms u) (A i j),
    fun k l u => rhs H M n (P.terms u) (B k l),
    fun i l w => lhs H M (Q.terms w) (C i l),
    fun j k w => rhs H M n (Q.terms w) (D j k), e, he⟩

variable {S : ℕ}

theorem row_bound (hd : 0 < d) (e : Fin d → Fin d → ℕ)
    (h : ∀ k l, d ^ 3 * e k l ≤ S) :
    d * (∑ k, ∑ l, e k l) ≤ S := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d^2 by positivity)
  rw [← mul_assoc, ← pow_succ]
  calc
    _ = ∑ k, ∑ l, d ^ 3 * e k l := by simp only [mul_sum]
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, S :=
      sum_le_sum fun k _ => sum_le_sum fun l _ => h k l
    _ = d ^ 2 * S := by simp [sq, mul_assoc]

theorem table_bound (hd : 0 < d) (e : Fin d → Fin d → Fin d → Fin d → ℕ)
    (h : ∀ i j k l, d ^ 3 * e i j k l ≤ S) :
    d ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, e i j k l ^ 2) ≤ S ^ 2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d^4 by positivity)
  rw [← mul_assoc, ← pow_add]
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, (d ^ 3 * e i j k l) ^ 2 := by
      simp only [mul_sum, mul_pow, ← pow_mul]
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, ∑ _ : Fin d, ∑ _ : Fin d, S ^ 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
        sum_le_sum fun l _ => Nat.pow_le_pow_left (h i j k l) 2
    _ = d ^ 4 * S ^ 2 := by simp; ring

/-- A uniform precision budget controls every row in absolute sum and
the whole table in squared error. Bounds use the integer numerator scale. -/
theorem uniform_compile (hd : 1 < d) (hH : 1 < H) (hM : M ∣ H)
    (hm : r ≤ m * (n + 1)) (hv : s ≤ v * (n + 1))
    (A B : Bank d r ℤ) (C D : Bank d s ℤ) (Y : Fin d → Fin d → Fin d → Fin d → ℕ)
    (hy : ∀ i j k l, Y i j k l < M)
    (hc : ∀ i j k l, score A B C D i j k l ≡ (Y i j k l : ℤ) [ZMOD (M : ℤ)])
    (hr : d ^ 3 * ((r + s) * (M - 1) ^ 2) ≤ H - 1) :
    ∃ (A' B' : Bank d m ℕ) (C' D' : Bank d v ℕ) (e : Fin d → Fin d → Fin d → Fin d → ℕ),
      (∀ i j k l, score A' B' C' D' i j k l % (M * H ^ n) =
        Y i j k l * H ^ n + e i j k l) ∧
      (∀ i j k l, d ^ 3 * e i j k l ≤ H ^ n) ∧
      (∀ i j, d * (∑ k, ∑ l, e i j k l) ≤ H ^ n) ∧
      d ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, e i j k l ^ 2) ≤ (H ^ n) ^ 2 := by
  have hd' : 0 < d := by omega
  have hd3 : 1 < d ^ 3 := one_lt_pow₀ hd (by decide)
  have hb : (r + s) * (M - 1) ^ 2 < H - 1 := by
    by_cases hz : (r + s) * (M - 1) ^ 2 = 0
    · omega
    · apply lt_of_lt_of_le _ hr
      simpa using Nat.mul_lt_mul_of_pos_right hd3 (Nat.pos_of_ne_zero hz)
  obtain ⟨A', B', C', D', e, he⟩ := compile hH hM hm hv A B C D Y hy hc hb
  have err : ∀ i j k l, d ^ 3 * e i j k l ≤ H ^ n := by
    intro i j k l
    apply Nat.le_of_mul_le_mul_left _ (show 0 < H - 1 by omega)
    rw [mul_left_comm]
    exact le_trans (Nat.mul_le_mul_left _ (he i j k l).2.2)
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hr)
  exact ⟨A', B', C', D', e, fun i j k l => (he i j k l).1, err,
    fun i j => row_bound hd' _ (err i j), table_bound hd' e err⟩

end TensorCuts.Fold

end
