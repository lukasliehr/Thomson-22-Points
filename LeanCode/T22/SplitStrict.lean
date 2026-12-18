import T22.SplitJointWindow
import T22.FaceFive

/-! A preferred contraction has an endpoint of degree four, or else
joins two fives in a child with no fours. Each option imposes a
necessary condition on the parent before any split is constructed. -/
noncomputable section
namespace T22.Split.Strict
open Layers Rank.Labels Finset

def Enough (G : AdjTable) (n : ℕ) (a b : Vertex) :=
  fours G + (n+1+min 2 (sevens G)) ≤ 24 + isFour G a + isFour G b

def Permit (G : AdjTable) (n : ℕ) (i : Vertex) :=
  ∃ a b, G i a = true ∧ G i b = true ∧ a ≠ b ∧ G a b = false ∧
    (Enough G n a b ∨ ((hood G i).card=6 ∧ fours G ≤ isFour G a + isFour G b))

def Shape (H : AdjTable) (x y : Vertex) :=
  ((hood H x).card = 4 ∨ (hood H y).card = 4) ∨
  ((hood H x).card = 5 ∧ (hood H y).card = 5 ∧ fours H = 0)

def Opens (n q : ℕ) (children : Graph → Prop) :=
  Prefix n q ∧ (Vacant q n → ∀ i : Vertex, i.val < n → ¬ Excluded (edge q) i →
    Permit (edge q) n i → ∃ R, cycles q n i R = true ∧
      ∀ s r, s+2 ≤ r → r < R.d → ¬ (s=0 ∧ r+1=R.d) →
        Best (newEdge q n i R s r) i (vertex n) → Layers.Budget (newEdge q n i R s r) (n+1) →
        Pivot (fours (edge q)) n (newEdge q n i R s r) i (vertex n) →
        Shape (newEdge q n i R s r) i (vertex n) →
        ∃ t, Same (newEdge q n i R s r) (edge t) ∧ children t)

inductive Tree : ℕ → Graph → Prop where
  | old {n q} (h : Joint.Tree 3 n q) : Tree n q
  | go {n q} (hn : n < 22) (children : Graph → Prop)
      (opened : Opens n q children ∨ Three.Covers n q children)
      (next : ∀ t, children t → Restrict.Bounds 3 0 (n+1) (edge t) →
        JointLimit 3 (n+1) (edge t) → Tree (n+1) t) : Tree n q

def Visits (n : ℕ) (src : List Graph) :=
  ∀ t ∈ src, Restrict.Bounds 3 0 n (edge t) → JointLimit 3 n (edge t) → Tree n t

theorem Visits.ofPrior {n src} (h : Joint.Visits 3 n src) : Visits n src :=
  fun g hg b j => .old (h g hg b j)

theorem Opens.prior {n q children} (h : PruneOpens n q children) : Opens n q children :=
  ⟨h.1,fun free i hi live _ =>
    let ⟨r,hc,step⟩ := h.2 free i hi live
    ⟨r,hc,fun s t l u a best cap pivot _ => step s t l u a best cap pivot⟩⟩

end T22.Split.Strict
#print axioms T22.Split.Strict.Opens.prior
