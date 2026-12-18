import T22.State

/-! Translate a surviving graph6 row back into a marking and its closed cuts. -/
noncomputable section
namespace T22.Census
open Rank.Labels Endgame
open scoped RealInnerProductSpace

variable {Y : Config} {r : Row}

theorem occupied (h : ¬ Full Y (graph r)) :
    ∃ i ∈ List.range r.mesh.edges.length, (marking r.mesh Y).getD i false = true :=
  Classical.byContradiction fun hnone =>
    have all (e : Edge) (he : e ∈ r.mesh.edges) : 0.475 ≤ product Y e :=
      let ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp he
      le_of_not_gt fun ht => hnone ⟨i,List.mem_range.mpr hi,
        (marking_edge Y hi).mpr (((edge_at hi).trans eq).symm ▸ ht)⟩
    h fun i j a => ((matches_row r i j).mp a).elim (all (i,j)) fun b =>
      (all (j,i) b).trans_eq (real_inner_comm _ _)

theorem realizes (hy : State Y (graph r)) (hn : ¬ Full Y (graph r)) :
    Realizes r.mesh Y :=
  have inc : IncludesContacts r.mesh Y :=
    fun i j ne t => (matches_row r i j).mp (hy.includes i j ne t)
  have ind : Independent r.mesh Y :=
    fun i j k a b c => hy.independent i j k ((matches_row r i j).mpr a)
      ((matches_row r i k).mpr b) ((matches_row r j k).mpr c)
  ⟨⟨occupied hn,fun i => enough_contacts inc (hy.lower i),
      fun _ _ t => no_triangle ind t⟩, hy.strict, inc,
    fun e he => hy.edgeLo _ _ ((matches_row r e.1 e.2).mpr (Or.inl he)),
    fun i j k a b c =>
      let ⟨v,d,hv,hd,hi,hj,hk,hs⟩ := hy.height i j k ((matches_row r i j).mpr a)
        ((matches_row r i k).mpr b) ((matches_row r j k).mpr c)
      ⟨v,d,hv,hd,hi,hj,hk,fun ht z x y =>
        hs ht z ((matches_row r i z).mpr x) ((matches_row r j z).mpr y)⟩⟩

theorem no_final_row (hc : Comparisons) (hy : State Y (weak.row (index r)))
    (hn : ¬ Full Y (weak.row (index r))) : False :=
  have hr : Realizes r.mesh Y :=
    realizes (r := r) ((finalRecord r).2.1 ▸ hy) ((finalRecord r).2.1 ▸ hn)
  (exclusion (r := r) hc hy.minimal.1 (stationary_of_minimizes hy.minimal) hr).not_ge hy.bound

end T22.Census
