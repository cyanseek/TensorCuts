module

public import TensorCuts.Greedy
public import Mathlib.Data.Fintype.Prod

/-!
# Shift schedules for packed high fields

Physical bit p (starting at zero) is at level p+1. A shift moves
all surviving bits simultaneously. The last block exposes each
writable bit to the unrestricted decoder at level zero.
-/

@[expose] public section

namespace TensorCuts.Routing

def fields (low n t : ℕ) (i : Fin n × Fin t) := low + i.2.val + 1

def shift (B d : ℕ) : List Wire :=
  (List.range (B-d)).map fun i => ⟨d+i+1, i+1⟩

def storeWords (B m : ℕ) : List Wire :=
  (List.replicate m ((List.range B).map fun i => Wire.mk (i+1) 0)).flatten

def pack (B m : ℕ) (ds : List ℕ) := ds.map (shift B) ++ [storeWords B m]

theorem ordered_shift (B d : ℕ) : Ordered (shift B d) := by
  exact List.pairwise_map.mpr (List.pairwise_le_range.imp (fun h => Nat.succ_le_succ h))

theorem ordered_store (B m : ℕ) : Ordered (storeWords B m) := by
  have zero (x : Wire) (hx : x ∈ storeWords B m) : x.dst = 0 := by
    obtain ⟨l, hl, mem⟩ := List.mem_flatten.mp hx
    rw [(List.mem_replicate.mp hl).2] at mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    rfl
  exact (List.pairwise_of_forall (l := storeWords B m) (fun _ _ => True.intro)).imp_of_mem
    fun a b _ => le_of_eq ((zero _ a).trans (zero _ b).symm)

theorem ordered_pack (B m : ℕ) (ds : List ℕ) : ∀ b ∈ pack B m ds, Ordered b := by
  intro b hb
  rcases List.mem_append.mp hb with left | right
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp left
    exact ordered_shift B d
  · rw [List.mem_singleton.mp right]
    exact ordered_store B m


set_option maxRecDepth 2500 in
set_option maxHeartbeats 800000 in
/-- Three shifts retain 28 of 32 bits. Four retain every bit. -/
theorem nibble_capacity :
    capacity (fields 4 8 4) (pack 8 4 [4,4,4]) 0 = 28 ∧
    capacity (fields 4 8 4) (pack 8 4 [4,4,4,4]) 0 = 32 := by
  decide +kernel

/-- With only two low writable positions, order can matter. -/
theorem order_sensitive :
    capacity (fun _ : Fin 2 => 3) [shift 4 1, shift 4 2, [⟨1,0⟩, ⟨1,0⟩]] 0 = 1 ∧
    capacity (fun _ : Fin 2 => 3) [shift 4 2, shift 4 1, [⟨1,0⟩, ⟨1,0⟩]] 0 = 2 := by
  decide +kernel

/-- Perfect recovery is attainable with four whole-word moves. -/
theorem nibble_perfect :
    ∃ (V : View ((Fin 8 × Fin 4) → Bool)) (read : ((Fin 8 × Fin 4) → Bool) → (Fin 8 × Fin 4) → Bool),
      Runs Bool (pack 8 4 [4,4,4,4]) (initial Bool (fields 4 8 4)) V ∧
      sees V 0 read ∧ hits read = 2^32 := by
  obtain ⟨V, r, run, dec, exactCount⟩ :=
    optimal Bool (fields 4 8 4) (ordered_pack 8 4 [4,4,4,4]) 0
  rw [nibble_capacity.2, Fintype.card_bool] at exactCount
  exact ⟨V, r, run, dec, exactCount⟩

end TensorCuts.Routing

end
