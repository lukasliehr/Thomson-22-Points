import T22.SplitLimit

/-! Two finite boundaries for incremental replay. Each piece maps a
source interval only into the target prefix actually available at that
point. Combining pieces requires an explicit monotonicity proof. -/
noncomputable section
open T22.Rank.Labels
namespace T22.Split
open Layers

def takeRows (a : Flat) (k : ℕ) : Flat := ⟨k, a.key⟩

variable {a b : Flat} {n lo hi k u v : ℕ}
theorem lift_row {g : Graph} (h : g ∈ (takeRows b u).list) (e : u ≤ v) :
    g ∈ (takeRows b v).list :=
  let ⟨i,hi,eq⟩ := List.mem_map.mp h
  List.mem_map.mpr ⟨i,List.mem_range.mpr (lt_of_lt_of_le (List.mem_range.mp hi) e),eq⟩

theorem Gate.Slice.widen (piece : Gate.Slice a (takeRows b u) n lo hi) (e : u ≤ v) :
    Gate.Slice a (takeRows b v) n lo hi :=
  fun j jl jh cap =>
    have h := piece j jl jh cap
    ⟨h.1,fun i hi live =>
      let ⟨R,r,s⟩ := h.2 i hi live
      ⟨R,r,fun x y m l k best lim =>
         let ⟨z,hz,hmem⟩ := s x y m l k best lim
         ⟨z,hz,lift_row hmem e⟩⟩⟩

theorem Gate.Slice.link (first : Gate.Slice a (takeRows b u) n lo k)
    (second : Gate.Slice a (takeRows b v) n k hi) (e : u ≤ v) :
    Gate.Slice a (takeRows b v) n lo hi :=
  (first.widen e).join second

structure Remainder (a b : Flat) (n stop dest : ℕ) : Prop where
  incoming : ∀ k, stop ≤ k → k < a.size → Layers.Budget (edge (a.row k)) n →
    Tight n (a.row k)
  outgoing : Suitable (n+1) (takeRows b dest).list

theorem Gate.Slice.partial_ok (h : Gate.Slice a (takeRows b v) n 0 hi) (hn : n < 22)
    (r : Remainder a b n hi v) : Suitable n a.list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ if l : j < hi then
      fun lim => Tight.descend hn _
        (TightOpens.ofOpens (h j (Nat.zero_le _) l lim.1)) r.outgoing
    else r.incoming j (le_of_not_gt l) (List.mem_range.mp hj)

structure Remainder8 (a b : Flat) (n stop dest : ℕ) : Prop where
  incoming : ∀ k, stop ≤ k → k < a.size → Limited (edge (a.row k)) → Focus n (a.row k)
  outgoing : Sufficient (n+1) (takeRows b dest).list

theorem Gate.Slice.partial8 (h : Gate.Slice a (takeRows b v) n 0 hi) (hn : n < 22)
    (r : Remainder8 a b n hi v) : Sufficient n a.list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ if l : j < hi then
      fun lim => Focus.descend hn _ (h j (Nat.zero_le _) l lim) r.outgoing
    else r.incoming j (le_of_not_gt l) (List.mem_range.mp hj)

end T22.Split
#print axioms T22.Split.Gate.Slice.partial_ok
