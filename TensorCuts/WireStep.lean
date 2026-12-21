module

public import TensorCuts.ForkIdentity

/-!
# Replacing two edges in a larger graph

The unaffected edges form the tail. Two fresh vertices consume pairs of
old indices. The new bond is bounded by a supplied crossing factorization.
-/

@[expose] public section

namespace TensorCuts.Recross

open Finset

variable {K n w : ℕ} {e f : Wire} {tail : List Wire} {R : Score}

def inside (n : ℕ) (e : Wire) : Prop := e.a < n ∧ e.b < n

instance (e : Wire) (n : ℕ) : Decidable (inside n e) := by unfold inside; infer_instance

theorem network_local (h : Network K tail R) (hn : ∀ d ∈ tail, inside n d)
    {z z' : Assignment} (he : ∀ i < n, z i = z' i) : R z = R z' := by
  induction h with
  | nil => rfl
  | @cons a l x y ha _ ih =>
    obtain ⟨u,v,hf⟩ := ha
    obtain ⟨ha,hb⟩ := hn a (by simp)
    rw [Pi.mul_apply,Pi.mul_apply,hf,hf,he _ ha,he _ hb,ih (fun d hd => hn d (by simp [hd]))]

def branchEdges (n a b c d p q w : ℕ) (l : List Wire) : List Wire :=
  ⟨a,n,p⟩ :: ⟨c,n,q⟩ :: ⟨b,n+1,p⟩ :: ⟨d,n+1,q⟩ :: ⟨n,n+1,w⟩ :: l

def branch {p q : ℕ} (n a b c d : ℕ) (l r : Legs p) (s t : Legs q)
    (X : Kernel) (R : Score) : Score :=
  outer l a n Prod.fst * (outer s c n Prod.snd *
    (outer r b (n+1) Prod.fst * (outer t d (n+1) Prod.snd *
      ((fun z => X (z n) (z (n+1))) * R))))

theorem branch_network {a b c d p q : ℕ} {l r : Legs (K^p)} {s t : Legs (K^q)}
    {X : Kernel} (hX : Sized (K^w) X) (h : Network K tail R) :
    Network K (branchEdges n a b c d p q w tail) (branch n a b c d l r s t X R) := by
  obtain ⟨u,v,hx⟩ := hX
  exact .cons (outer_form _ _ _ _ _) (.cons (outer_form _ _ _ _ _)
    (.cons (outer_form _ _ _ _ _) (.cons (outer_form _ _ _ _ _)
      (.cons ⟨u,v,fun z => hx (z n) (z (n+1))⟩ h))))

def consume (n p q : ℕ) (T : Score) : Score :=
  contract n (@enc p q) (contract (n+1) (@enc p q) T)

theorem branch_consume {a b c d p q : ℕ} (ha : a < n) (hb : b < n)
    (hc : c < n) (hd : d < n) (l r : Legs p) (s t : Legs q)
    (X : Kernel) (h : Network K tail R) (hn : ∀ e ∈ tail, inside n e)
    (z : Assignment) :
    consume n p q (branch n a b c d l r s t X R) z =
      combine (fun i => l i (z a)) (fun i => r i (z b))
        (fun i => s i (z c)) (fun i => t i (z d)) X (R z) := by
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  let z' := put (put z n (enc u)) (n+1) (enc v)
  have same (i : ℕ) (hi : i < n) : z' i = z i := by
    simp [z',put,hi.ne,show i ≠ n + 1 by omega]
  have first : z' n = enc u := by simp [z',put]
  have second : z' (n+1) = enc v := by simp [z',put]
  change branch n a b c d l r s t X R z' = _
  simp only [branch,Pi.mul_apply]
  rw [eval_outer a n l _ z' u.1 (by rw [first]; rfl),
    eval_outer c n s _ z' u.2 (by rw [first]; rfl),
    eval_outer b (n+1) r _ z' v.1 (by rw [second]; rfl),
    eval_outer d (n+1) t _ z' v.2 (by rw [second]; rfl),
    first,second,same _ ha,same _ hb,same _ hc,same _ hd,network_local h hn same]

def sameEdges (n : ℕ) (e f : Wire) (x : ℕ) (tail : List Wire) :=
  branchEdges n e.a e.b f.a f.b e.w f.w x tail

def oppositeEdges (n : ℕ) (e f : Wire) (y : ℕ) (tail : List Wire) :=
  branchEdges n e.a e.b f.b f.a e.w f.w y tail

theorem expand_network {x y : ℕ} {T : Score}
    (h : Network K (e::f::tail) T) (hn : ∀ d ∈ e::f::tail, inside n d)
    (cross : IntegralCross (K^e.w) (K^f.w) (K^x) (K^y)) :
    ∃ A B, Network K (sameEdges n e f x tail) A ∧
      Network K (oppositeEdges n e f y tail) B ∧
      T = consume n (K^e.w) (K^f.w) A + consume n (K^e.w) (K^f.w) B := by
  obtain ⟨X,Y,hX,hY,hXY⟩ := cross
  have ⟨ha,hb⟩ := hn e (by simp)
  have ⟨hc,hd⟩ := hn f (by simp)
  have ht (i : Wire) (hi : i ∈ tail) := hn i (by simp [hi])
  cases h with
  | cons h₁ h₂ =>
    cases h₂ with
    | @cons _ _ _ Z h₃ h₄ =>
      obtain ⟨l,r,h₅⟩ := h₁
      obtain ⟨s,t,h₆⟩ := h₃
      refine ⟨branch n e.a e.b f.a f.b l r s t X Z,
        branch n e.a e.b f.b f.a l r t s Y Z,
        branch_network hX h₄,branch_network hY h₄,?_⟩
      funext z
      simp only [Pi.mul_apply,Pi.add_apply,h₅,h₆]
      rw [branch_consume ha hb hc hd l r s t X h₄ ht,
        branch_consume ha hb hd hc l r t s Y h₄ ht]
      exact fork_expansion _ _ _ _ _ _ _ hXY

end TensorCuts.Recross
