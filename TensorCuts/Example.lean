module

public import TensorCuts.Registers
public import Mathlib.Tactic.Ring

@[expose] public section

namespace TensorCuts.Example

/-- Pair notation with the first entry at false. -/
def pair {α : Type} (a b : α) : Bool → α
  | false => a
  | true => b

/-- Both inputs have radix m². Register 0 sees a·y modulo m.
Register 1 sees m·b·x + c·y modulo m³. -/
def taps (m a b c : ℤ) := pair (pair 0 a) (pair (m*b) c)

/-- For any integer tap multipliers and arbitrary decoder the two
registers cannot meet the stated two-error specification, despite
having exactly as many nominal states as input pairs. -/
theorem impossible {m : ℕ} (hm : 1 < m) (a b c : ℤ)
    (D : Bool → ℤ) (E : Bool → Bool → ℤ) (readout : (Bool → ℤ) → Bool → ℤ)
    (rows : RowTest (pair (m*m) m) (fun i => D i * (pair 1 m i : ℕ))
      (fun i j => E i j * (pair 1 m j : ℕ))) :
    ¬ Realizes (fun _ => m*m) D (linearError _ E)
      (fun x => registers (pair (m : ℤ) ((m : ℤ)^3)) (taps m a b c) (digit x)) readout := by
  intro valid
  have hm0 : 0 < m := by omega
  have h := strided_capacity (q := pair (m*m) m) (s := pair 1 m)
    (g := fun _ => (m : ℤ)) (w := pair 1 (m*m))
    (B := pair (pair 0 a) (pair b c)) valid
    (by intro i; cases i <;> simp [pair]; omega)
    (by intro i; cases i <;> simp [pair])
    (by intro i; exact_mod_cast (show 0 < m by omega))
    (by intro k; cases k <;> simp [pair]; ring)
    (by intro k; cases k <;> simp [pair, hm0])
    (by intro k j _; cases k <;> cases j <;> simp [taps, pair] <;> ring)
    rows
  simp only [Fintype.prod_bool, pair, mul_one] at h
  have hp : 0 < m*m := Nat.mul_pos (by omega) (by omega)
  have hgt := Nat.mul_lt_mul_of_pos_right hm hp
  nlinarith

end TensorCuts.Example

end
