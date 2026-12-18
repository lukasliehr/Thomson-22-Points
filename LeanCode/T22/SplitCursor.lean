import T22.SplitClosed

/-! Two adjacent search intervals after some order-18 parents were
fully discharged down to the empty final layer. A later interval can be
used independently by giving its own checked membership theorem. -/
noncomputable section
namespace T22.Split
open Layers Rank.Labels

def Seg (n : ℕ) (a : Flat) (lo hi : ℕ) := ∀ j, lo ≤ j → j < hi →
  Layers.Budget (edge (a.row j)) n → PlanStep n (a.row j)

structure Cursor (n : ℕ) (src dst : Flat) (stop start limit : ℕ) : Prop where
  input : Seg n src stop src.size
  output : Seg (n+1) dst start limit

variable {a b : Flat} {n lo hi stop : ℕ}

theorem complete_prefix (old : Advanceable n (takeRows a lo).list)
    (rest : Seg n a lo hi) : Advanceable n (takeRows a hi).list :=
  fun g hg =>
    let ⟨k,hk,e⟩ := List.mem_map.mp hg
    if h : k < lo then old _ (List.mem_map.mpr ⟨k,List.mem_range.mpr h,e⟩)
    else e ▸ rest k (le_of_not_gt h) (List.mem_range.mp hk)

theorem gate_cursor (h : Gate.Slice a (takeRows b hi) n 0 stop) (hn : n < 22)
    (old : Advanceable (n+1) (takeRows b lo).list) (r : Cursor n a b stop lo hi) :
    Advanceable n a.list :=
  have step := complete_prefix old r.output
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ if l : j < stop then
      fun lim => PlanStep.descend hn _ (PivotOpens.ofOpens (h j (Nat.zero_le _) l lim.1)) step
    else r.input j (le_of_not_gt l) (List.mem_range.mp hj)

end T22.Split
#print axioms T22.Split.gate_cursor
