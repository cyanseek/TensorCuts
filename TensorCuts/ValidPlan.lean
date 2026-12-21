module

public import TensorCuts.WireStep

/-!
# From a checked trace of crossings to integer factors

Besides numerical feasibility the checker tracks the untouched edges
as a multiset. A proof needs only the finite two-wire identities for
the actual calls in the trace.
-/

@[expose] public section

namespace TensorCuts.Recross

def rest (g : Net) (i j : ℕ) :=
  (g.edges.erase g.edges[i]!).erase g.edges[j]!

def coherent (g : Net) (i j x y : ℕ) : Bool :=
  let e := g.edges[i]!
  let f := g.edges[j]!
  let t := rest g i j
  decide (∀ a ∈ e::f::t, inside g.n a) &&
    decide (g.edges.Perm (e::f::t)) &&
    decide ((sameEdges g.n e f x t).Perm (nextNet g i j false x).edges) &&
    decide ((oppositeEdges g.n e f y t).Perm (nextNet g i j true y).edges)

def layout (g : Net) : Plan → Bool
| .leaf _ => true
| .fork i j x y a b =>
    coherent g i j x y && layout (nextNet g i j false x) a &&
      layout (nextNet g i j true y) b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem wiring : layout seed examplePlan = true := by decide +kernel

def Supply (K : ℕ) (g : Net) : Plan → Prop
| .leaf _ => True
| .fork i j x y a b =>
    IntegralCross (K^g.edges[i]!.w) (K^g.edges[j]!.w) (K^x) (K^y) ∧
    Supply K (nextNet g i j false x) a ∧ Supply K (nextNet g i j true y) b

def fitsBank (l : Limits) (bank c : ℕ) : Prop :=
  ((bank = 42 ∧ c ≤ l.a) ∨ (bank = 26 ∧ c ≤ l.b)) ∨ (bank = 38 ∧ c ≤ l.c)

inductive Built (K : ℕ) (l : Limits) : Plan → Score → Prop
| leaf {m c f} (cap : fitsBank l (m % 64) c) (sep : Separated m (K^c) f) :
    Built K l (.leaf m) f
| add {i j x y a b f g} (ha : Built K l a f) (hb : Built K l b g) :
    Built K l (.fork i j x y a b) (f+g)

variable {K : ℕ} {g : Net} {p : Plan} {l : Limits} {F : Score}

theorem contract_built {J : Type} [Fintype J] (n : ℕ) (u : J → Value)
    (h : Built K l p F) : Built K l p (contract n u F) := by
  induction h with
  | leaf cap sep => exact .leaf cap (separated_contract n u sep)
  | @add _ _ _ _ _ _ f t _ _ ih jh =>
    have eq : contract n u (f+t) = contract n u f + contract n u t := by
      funext z
      simp [contract,Finset.sum_add_distrib]
    rw [eq]
    exact .add ih jh

theorem realize (hc : check l g p = true) (hl : layout g p = true)
    (hs : Supply K g p) (hn : Network K g.edges F) : Built K l p F := by
  induction p generalizing F g with
  | leaf m =>
    simp only [check,allowed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      decide_eq_true_eq] at hc
    exact .leaf (c := cost g m) hc.2 (network_cut hn m)
  | fork i j x y a b ha hb =>
    simp only [check,Bool.and_eq_true] at hc
    simp only [layout,Bool.and_eq_true] at hl
    obtain ⟨⟨hd,hl₁⟩,hl₂⟩ := hl
    simp only [coherent,Bool.and_eq_true,decide_eq_true_eq] at hd
    obtain ⟨⟨⟨ht,he⟩,h1⟩,h2⟩ := hd
    rw [Supply] at hs
    obtain ⟨A,B,hA,hB,hF⟩ := expand_network (network_perm he hn) ht hs.1
    have u := ha hc.1.2 hl₁ hs.2.1 (network_perm h1 hA)
    have v := hb hc.2 hl₂ hs.2.2 (network_perm h2 hB)
    rw [hF]
    exact .add (contract_built _ _ (contract_built _ _ u))
      (contract_built _ _ (contract_built _ _ v))

/-- A uniform version of the only external input. -/
def Available (p q x y : ℕ) : Prop :=
  ∃ M : ℕ, ∀ K ≥ M, IntegralCross (K^p) (K^q) (K^x) (K^y)

def ShiftedLaw : Prop :=
  ∀ p q x y : ℕ, 0 < p → 0 < q → 0 < x → 0 < y →
    2*(p^2+q^2) < x^2+y^2 → Available p q x y

theorem eventually_supplied (law : ShiftedLaw) (hc : check l g p = true) :
    ∃ M : ℕ, ∀ K ≥ M, Supply K g p := by
  induction p generalizing g with
  | leaf m => exact ⟨0,fun _ _ => trivial⟩
  | fork i j x y a b ha hb =>
    simp only [check,Bool.and_eq_true] at hc
    obtain ⟨⟨had,h1⟩,h2⟩ := hc
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at had
    obtain ⟨⟨⟨⟨⟨_,hp⟩,hq⟩,hx⟩,hy⟩,hxy⟩ := had
    obtain ⟨M,hm⟩ := law _ _ _ _ hp hq hx hy hxy
    obtain ⟨S,hs⟩ := ha h1
    obtain ⟨T,ht⟩ := hb h2
    refine ⟨max M (max S T),fun k hk => ?_⟩
    rw [Supply]
    obtain ⟨hM,hST⟩ := max_le_iff.mp hk
    have ⟨hS,hT⟩ := max_le_iff.mp hST
    exact ⟨hm k hM,hs k hS,ht k hT⟩

end TensorCuts.Recross
