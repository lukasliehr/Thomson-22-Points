import T22.SplitBoostPage
import T22.RankCensusRapid

/-! Join intervals checked using either the charged rectangle or
the remaining cyclic-link criterion on the same exact destination. -/
noncomputable section
namespace T22.Split.Joint
open Layers Rank.Labels

def Mixed (a b : Flat) (n lo hi : ℕ) :=
  Visits 3 (n+1) b.list → ∀ j, lo ≤ j → j < hi →
    Restrict.Bounds 3 0 n (edge (a.row j)) → JointLimit 3 n (edge (a.row j)) → Tree 3 n (a.row j)

variable {a b : Flat} {n lo mid hi : ℕ}

theorem Mixed.link (hn : n < 22) (h : LowRank.Slice 3 a b n lo hi) : Mixed a b n lo hi :=
  h.go hn

theorem Mixed.direct (hn : n < 22) (h : Boost.Slice a b n lo hi) : Mixed a b n lo hi :=
  fun next j jl ju cap _ =>
    Tree.go hn _ (Or.inr (h j jl ju cap)) fun t ht c l =>
      next t ((ht.resolve_right (fun bad => bad l)).resolve_right (fun bad => bad c)) c l

theorem Mixed.join (h : Mixed a b n lo mid) (t : Mixed a b n mid hi) : Mixed a b n lo hi :=
  fun next j jl ju =>
    (lt_or_ge j mid).elim (h next j jl) fun lb => t next j lb ju

theorem Mixed.next (h : Mixed a b n 0 a.size) (s : Visits 3 (n+1) b.list) : Visits 3 n a.list :=
  fun _ hm =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hm
    e ▸ h s j (Nat.zero_le _) (List.mem_range.mp hj)

theorem build_leaf (h : Rejected a 0 a.size) : Visits 3 22 a.list :=
  fun t ht cap _ => Tree.old (.old (Three.Visits.prior (Stars.Visits.prior h.finish)
    t ht cap.budget))

end T22.Split.Joint
#print axioms T22.Split.Joint.Mixed.next
#print axioms T22.Split.Joint.build_leaf
