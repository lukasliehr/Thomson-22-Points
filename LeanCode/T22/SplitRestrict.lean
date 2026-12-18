import T22.SplitEnvelope
import T22.SplitSixSparse

/-! A stronger, independently proved input need only be supplied for
the remaining addresses. All pre-existing complete continuations still
apply through the previous degree and count bounds. -/
noncomputable section
namespace T22.Split.Restrict
open Layers Rank.Labels Drawing

inductive Tree (f e : ℕ) : ℕ → Graph → Prop where
  | old {n q} (h : Three.Plan n q) : Tree f e n q
  | go {n q} (hn : n < 22) (children : Graph → Prop) (opened : Three.Branch n q children)
      (next : ∀ t, children t → Bounds f e (n+1) (edge t) → Tree f e (n+1) t) : Tree f e n q

def Visits (f e n : ℕ) (src : List Graph) : Prop :=
  ∀ t ∈ src, Bounds f e n (edge t) → Tree f e n t

variable {f e n q : ℕ} {G H : AdjTable} {u v x y : Vertex}

theorem Tree.advance (p : Tree f e n q) (hn : n < 22) (c : Contractible H u v x y)
    (best : Best H u v) (rule : Pivot (fours (merge H u v)) (n+1) H u v)
    (pair : Paired (merge H u v)) (size : (support (merge H u v)).card = n)
    (same : Same (edge q) (merge H u v)) (t : Path f e (n+1) H) :
    ∃ g, Same (edge g) H ∧ Tree f e (n+1) g :=
  match p with
  | .old prior =>
    let ⟨g,eq,h⟩ := prior.advance hn c best rule pair size same t.base
    ⟨g,eq,.old h⟩
  | .go _ children opened next =>
    have step : ∃ g, Same (edge g) H ∧ children g :=
      opened.elim (fun h => h.advance hn c best rule.forget_one size same t.base.budget.forget_one)
        (fun h => h.advance hn c best rule pair same t.base.budget.forget_one)
    let ⟨g,eq,hg⟩ := step
    ⟨g,eq,next g hg (t.bounds.pull eq)⟩

theorem follow (closed : Visits f e 17 flat17.list)
    (der : Path f e n G) (lo : 17 ≤ n) (hi : n ≤ 22) :
    ∃ t, Same (edge t) G ∧ Tree f e n t :=
  have start {m : ℕ} {H : AdjTable} (eq : 17 = m) (p : Path f e m H) :
      ∃ t, Same (edge t) H ∧ Tree f e m t :=
    let ⟨t,ht,same⟩ := priority17 _ (eq.symm ▸ p.base.ordinary.preferred)
    ⟨t,same,eq ▸ closed t ht (eq.symm ▸ p.bounds.pull same)⟩
  by
    induction der with
    | oct h cap => omega
    | @contract n H i j a b c selected cap rule pair size prev ih =>
      exact if x : 17 ≤ n then
        let ⟨g,hg,checked⟩ := ih x (by omega)
        checked.advance hi c selected rule pair size hg (.contract c selected cap rule pair size prev)
      else start (by omega) (.contract c selected cap rule pair size prev)

theorem Tree.last (h : Tree f e 22 q) : Tail 8 22 q :=
  match h with
  | .old p => p.last
  | .go hn _ _ _ => False.elim ((lt_irrefl _) hn)

structure Remaining (f e stop lim size count : ℕ) : Prop where
  input : ∀ j, stop ≤ j → j < flat17.size →
    Bounds f e 17 (edge (flat17.row j)) → Tree f e 17 (flat17.row j)
  output : ∀ j, 2176 ≤ j → j < lim → ¬ (3104 ≤ j ∧ j < 3136) →
    ¬ Discharged j → ¬ Finished size j → ¬ Three.SaturatedAt count j → ¬ Three.Dormant j →
    Bounds f e 18 (edge (flat18.row j)) → Tree f e 18 (flat18.row j)

variable {stop lim size count j : ℕ}

theorem Remaining.at18 (h : Remaining f e stop lim size count)
    (drop : Stars.Slice degreeSkip noResults 18 0 size)
    (high : Three.Visits 18 (takeRows seven18 count).list)
    (hi : j < lim) (cap : Bounds f e 18 (edge (flat18.row j))) :
    Tree f e 18 (flat18.row j) := by
  have weak := cap.budget.forget_one
  by_cases k : j < 2048
  · exact .old (.old (closed_two _ (List.mem_map.mpr ⟨j,List.mem_range.mpr k,rfl⟩) weak))
  by_cases l : j < 2176
  · exact .old (.old (nearby j (by omega) l weak))
  by_cases t : 3104 ≤ j ∧ j < 3136
  · exact .old (.old (contest_win j t.1 t.2 weak))
  by_cases d : Discharged j
  · exact .old (.old (.old ((discharged d weak).prune)))
  by_cases a : Finished size j
  · exact .old (.old (a.plan drop))
  by_cases b : Three.SaturatedAt count j
  · exact .old (b.plan high cap.budget)
  by_cases c : Three.Dormant j
  · exact .old c.plan
  exact h.output j (by omega) hi t d a b c cap

theorem Remaining.ready (h : Remaining f e stop lim size count)
    (pg : Gate.Slice flat17 (takeRows flat18 lim) 17 0 stop)
    (drop : Stars.Slice degreeSkip noResults 18 0 size)
    (high : Three.Visits 18 (takeRows seven18 count).list) : Visits f e 17 flat17.list :=
  have step : Visits f e 18 (takeRows flat18 lim).list :=
    fun _ hx =>
      let ⟨j,hj,eq⟩ := List.mem_map.mp hx
      eq ▸ h.at18 drop high (List.mem_range.mp hj)
  fun _ hx =>
    let ⟨j,hj,eq⟩ := List.mem_map.mp hx
    eq ▸ if u : j < stop then
      fun b => Tree.go (by decide) _
        (Or.inl (PruneOpens.ofOpens (pg j (Nat.zero_le _) u b.budget.1))) step
    else h.input j (le_of_not_gt u) (List.mem_range.mp hj)

theorem Remaining.cover (h : Remaining f e stop lim size count)
    (pg : Gate.Slice flat17 (takeRows flat18 lim) 17 0 stop)
    (drop : Stars.Slice degreeSkip noResults 18 0 size)
    (high : Three.Visits 18 (takeRows seven18 count).list)
    (T : Atlas) (q : ℕ) (elig : Eligible T q) (stack : Stack 22 (relation T))
    (cap : ∀ i, T.degree i ≤ 8) (three : T.fours ≤ 3)
    (one : 1 ≤ f) (small : T.fours ≤ f) (few : eights (relation T) ≤ e)
    (net : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  let ⟨_,eq,proof⟩ := follow (h.ready pg drop high)
    (Path.ofAtlas elig stack one (atlasBounds cap three small few)) (by decide) le_rfl
  final_iso elig cap net eq proof.last

theorem cap7 (h : Remaining 3 0 stop lim size count)
    (pg : Gate.Slice flat17 (takeRows flat18 lim) 17 0 stop)
    (drop : Stars.Slice degreeSkip noResults 18 0 size)
    (high : Three.Visits 18 (takeRows seven18 count).list)
    (T : Atlas) (q : ℕ) (elig : Eligible T q) (stack : Stack 22 (relation T))
    (cap : ∀ i, T.degree i ≤ 7) (three : T.fours ≤ 3)
    (net : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  h.cover pg drop high T q elig stack (fun i => (cap i).trans (by decide)) three
    (by decide) three (zero_eights cap) net

end T22.Split.Restrict
#print axioms T22.Split.Restrict.Remaining.cover
#print axioms T22.Split.Restrict.cap7
