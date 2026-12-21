module

public import TensorCuts.ValidPlan

/-!
# Collecting the leaves into three integer banks
-/

@[expose] public section

namespace TensorCuts.Recross

open Finset

def Limit (m w : ℕ) (f : Score) : Prop :=
  ∃ c, c ≤ w ∧ Separated m c f

def clip (z : Assignment) : Assignment := fun i => if i < 6 then z i else (0,0)

def exposeSix (f : Score) : Score := fun z => f (clip z)

variable {m w v K : ℕ} {f g : Score}

theorem expose_local {b : Bool} (h : LocalTo m b f) :
    LocalTo (m%64) b (exposeSix f) := by
  intro z z' hz
  apply h
  intro i hi
  by_cases ht : i < 6
  · have hb : (m%64).testBit i = b := by
      rw [show 64 = 2^6 by decide,Nat.testBit_mod_two_pow]
      simp [ht,hi]
    simp [clip,ht,hz i hb]
  · simp [clip,ht]

theorem expose_cut (h : Separated m w f) : Separated (m%64) w (exposeSix f) := by
  obtain ⟨J,ij,l,r,hj,hl,hr,hf⟩ := h
  exact ⟨J,ij,fun j => exposeSix (l j),fun j => exposeSix (r j),
    hj,fun j => expose_local (hl j),fun j => expose_local (hr j),fun z => hf (clip z)⟩

theorem limit_zero (m v : ℕ) : Limit m v 0 := by
  exact ⟨0,Nat.zero_le _,Empty,inferInstance,fun _ _ => 0,fun _ _ => 0,
    by simp,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ => by simp⟩

theorem limit_add (h : Limit m w f) (k : Limit m v g) :
    Limit m (w+v) (f+g) := by
  obtain ⟨a,ha,J,ij,l,r,hj,hl,hr,hf⟩ := h
  obtain ⟨b,hb,I,ii,p,q,hi,hp,hq,hg⟩ := k
  refine ⟨a+b,Nat.add_le_add ha hb,J ⊕ I,inferInstance,Sum.elim l p,
    Sum.elim r q,by simp [hj,hi],?_,?_,?_⟩
  · rintro (j|i)
    · exact hl j
    · exact hp i
  · rintro (j|i)
    · exact hr j
    · exact hq i
  · intro z
    rw [Fintype.sum_sum_type, Pi.add_apply,hf,hg]
    rfl

def count (m : ℕ) : Plan → ℕ
| .leaf t => if t % 64 = m then 1 else 0
| .fork _ _ _ _ p q => count m p + count m q

def Three (K a b c : ℕ) (l : Limits) (f : Score) : Prop :=
  ∃ A B C : Score, Limit 42 (a*K^l.a) A ∧ Limit 26 (b*K^l.b) B ∧
    Limit 38 (c*K^l.c) C ∧ exposeSix f = A+B+C

theorem collect {p : Plan} {l : Limits} (hK : 0 < K) (h : Built K l p f) :
    Three K (count 42 p) (count 26 p) (count 38 p) l f := by
  induction h with
  | @leaf m c f cap sep =>
    have he := expose_cut sep
    rcases cap with ((⟨ha,hw⟩|⟨ha,hw⟩)|⟨ha,hw⟩)
    · rw [ha] at he
      refine ⟨exposeSix f,0,0,?_,limit_zero _ _,limit_zero _ _,by simp⟩
      simp only [count,ha,↓reduceIte,one_mul]
      exact ⟨_,Nat.pow_le_pow_right hK hw,he⟩
    · rw [ha] at he
      refine ⟨0,exposeSix f,0,limit_zero _ _,?_,limit_zero _ _,by simp⟩
      simp only [count,ha,↓reduceIte,one_mul]
      exact ⟨_,Nat.pow_le_pow_right hK hw,he⟩
    · rw [ha] at he
      refine ⟨0,0,exposeSix f,limit_zero _ _,limit_zero _ _,?_,by simp⟩
      simp only [count,ha,↓reduceIte,one_mul]
      exact ⟨_,Nat.pow_le_pow_right hK hw,he⟩
  | @add _ _ _ _ _ _ f g _ _ ih jh =>
    obtain ⟨a,b,c,ha,hb,hc,hf⟩ := ih
    obtain ⟨d,e,t,hd,he,ht,hg⟩ := jh
    unfold Three
    simp only [count,add_mul]
    refine ⟨a+d,b+e,c+t,limit_add ha hd,limit_add hb he,limit_add hc ht,?_⟩
    change exposeSix f + exposeSix g = _
    rw [hf,hg]
    abel

set_option exponentiation.threshold 30000
def initial (K i j : ℕ) : Score :=
  fun z => ∑ t : Fin (K^10000), (if (z i).1 = t.val then (1:ℤ) else 0) *
    (if (z j).1 = t.val then 1 else 0)

def lookup (K : ℕ) : Score :=
  initial K 0 1 * (initial K 2 3 * (initial K 4 5 * 1))

theorem initial_edge (K i j : ℕ) : EdgeForm K ⟨i,j,10000⟩ (initial K i j) :=
  ⟨fun t z => if z.1 = t.val then 1 else 0,fun t z => if z.1 = t.val then 1 else 0,
    fun _ => rfl⟩

theorem initial_network (K : ℕ) : Network K seed.edges (lookup K) :=
  .cons (initial_edge K 0 1) (.cons (initial_edge K 2 3) (.cons (initial_edge K 4 5) .nil))

theorem assembled (hK : 0 < K) (h : Supply K seed examplePlan) :
    Three K 3 2 2 limits (lookup K) := by
  have hc := collect hK (realize seven_leaves wiring h (initial_network K))
  exact hc

end TensorCuts.Recross
