import T22.SplitPreserveOrder

/-! Priority-aware version of the split reduction. Endpoint exchanges
and link reversals preserve the priority of the contraction. -/
noncomputable section
open T22.Drawing Finset T22.Rank.Labels CAP.Enum
open scoped Classical
namespace T22.Split.Layers

end T22.Split.Layers
namespace T22.Split
open Layers
inductive Plan : ℕ → Graph → Prop where
  | endRow {g : Graph} (h : Endpoints g) : Plan 22 g
  | grow {g n : ℕ} (hn : n < 22) (rs : List Ring)
      (order : allRings g n rs (fun _ _ => true) = true)
      (targets : Graph → Prop) (next : ∀ t, targets t → Plan (n+1) t)
      (children : ∀ (i : Vertex) (R : Ring), i.val < n → rs[i.val]? = some R →
        ∀ s r, s+2 ≤ r → r < R.d → ¬ (s = 0 ∧ r+1 = R.d) →
          Best (newEdge g n i R s r) i (vertex n) → ∃ t, Same (newEdge g n i R s r) (edge t) ∧ targets t) : Plan n g

variable {k n q g : ℕ} {H : AdjTable} {source : List Graph}

theorem Plan.advance (hc : Plan n q) (hn : n < 22)
    (hs : Prefix n q → Selected q n H) :
    ∃ t, Same (edge t) H ∧ Plan (n+1) t :=
  match hc with
  | .endRow _ => False.elim ((lt_irrefl _) hn)
  | .grow _ _ order _ next children =>
    let ⟨i,_,_,_,hi,cut,graphs⟩ := hs (active hn order)
    let ⟨R,hm,hr⟩ := next_member order i hi
    let ⟨s,r,a,b,c,same,best⟩ := pick_selected hn order hr cut graphs
    let ⟨t,eq,h⟩ := children i R hi hm s r a b c best
    ⟨t,transfer eq same,next t h⟩

theorem start_plan (cover : Covers k source) (closed : ∀ q ∈ source, Plan k q)
    (e : k = n) (der : Preferred n H) : ∃ t, Same (edge t) H ∧ Plan n t :=
  have t : Stack k H := e.symm ▸ der.stack
  let ⟨g,hg,a⟩ := cover _ t
  ⟨g,a,e ▸ closed g hg⟩

theorem use_plan (cover : Covers k source) (closed : ∀ q ∈ source, Plan k q)
    (bound : 6 ≤ k) (der : Preferred n H) (lo : k ≤ n) (hi : n ≤ 22) :
    ∃ t, Same (edge t) H ∧ Plan n t := by
  induction der with
  | oct h => exact start_plan cover closed (le_antisymm lo bound) (.oct h)
  | @contract n H u v a b c selected size prev ih =>
    exact if x : k ≤ n then
      let ⟨g,hg,checked⟩ := ih x (by omega)
      checked.advance hi (fun hp => c.selected selected hi size hg hp)
    else start_plan cover closed (by omega) (.contract c selected size prev)

end T22.Split
