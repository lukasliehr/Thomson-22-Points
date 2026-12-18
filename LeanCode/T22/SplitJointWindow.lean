import T22.SplitGradeStep
import T22.SplitJointRule

/-! A stronger, independently proved input need only be supplied for
the remaining addresses. All pre-existing complete continuations still
apply through the previous degree and count bounds. -/
noncomputable section
namespace T22.Split.Joint
open Restrict (Path Bounds)
open Layers Rank.Labels Drawing

inductive Tree (B : ℕ) : ℕ → Graph → Prop where
  | old {n q} (h : Restrict.Tree 3 0 n q) : Tree B n q
  | go {n q} (hn : n < 22) (children : Graph → Prop) (opened : Three.Branch n q children)
      (next : ∀ t, children t → Bounds 3 0 (n+1) (edge t) → JointLimit B (n+1) (edge t) → Tree B (n+1) t) : Tree B n q

def Visits (B n : ℕ) (src : List Graph) : Prop :=
  ∀ t ∈ src, Bounds 3 0 n (edge t) → JointLimit B n (edge t) → Tree B n t

variable {B n q : ℕ} {G H : AdjTable} {u v x y : Vertex}

theorem Tree.advance (p : Tree B n q) (hn : n < 22) (c : Contractible H u v x y)
    (best : Best H u v) (rule : Pivot (fours (merge H u v)) (n+1) H u v)
    (pair : Paired (merge H u v)) (size : (support (merge H u v)).card = n)
    (same : Same (edge q) (merge H u v)) (t : Path 3 0 (n+1) H) (limit : JointLimit B (n+1) H) :
    ∃ g, Same (edge g) H ∧ Tree B (n+1) g :=
  match p with
  | .old prior =>
    let ⟨g,eq,h⟩ := prior.advance hn c best rule pair size same t
    ⟨g,eq,.old h⟩
  | .go _ children opened next =>
    have step : ∃ g, Same (edge g) H ∧ children g :=
      opened.elim (fun h => h.advance hn c best rule.forget_one size same t.base.budget.forget_one)
        (fun h => h.advance hn c best rule pair same t.base.budget.forget_one)
    let ⟨g,eq,hg⟩ := step
    ⟨g,eq,next g hg (t.bounds.pull eq) (limit.pull eq)⟩

theorem follow (closed : Visits B 17 flat17.list)
    (der : Path 3 0 n G) (lo : 17 ≤ n) (hi : n ≤ 22) (limit : JointLimit B n G) :
    ∃ t, Same (edge t) G ∧ Tree B n t :=
  have start {m : ℕ} {H : AdjTable} (eq : 17 = m) (p : Path 3 0 m H) (ok : JointLimit B m H) :
      ∃ t, Same (edge t) H ∧ Tree B m t :=
    let ⟨t,ht,same⟩ := priority17 _ (eq.symm ▸ p.base.ordinary.preferred)
    ⟨t,same,eq ▸ closed t ht (eq.symm ▸ p.bounds.pull same) (eq.symm ▸ ok.pull same)⟩
  by
    induction der with
    | oct h cap => omega
    | @contract n H i j a b c selected cap rule pair size prev ih =>
      exact if x : 17 ≤ n then
        have mark := c.joint_rule hi (Refined.lowerSeven cap) rule limit
        let ⟨g,hg,checked⟩ := ih x (by omega) mark.bound
        checked.advance hi c selected rule pair size hg (.contract c selected cap rule pair size prev) limit
      else start (by omega) (.contract c selected cap rule pair size prev) limit

theorem Tree.last (h : Tree B 22 q) : Tail 8 22 q :=
  match h with
  | .old p => p.last
  | .go hn _ _ _ => False.elim ((lt_irrefl _) hn)

structure Remaining (B stop lim size count done : ℕ) : Prop where
  input : ∀ j, stop ≤ j → j < flat17.size →
    Bounds 3 0 17 (edge (flat17.row j)) → JointLimit B 17 (edge (flat17.row j)) → Tree B 17 (flat17.row j)
  output : ∀ j, 2176 ≤ j → j < lim → ¬ (3104 ≤ j ∧ j < 3136) →
    ¬ Discharged j → ¬ Finished size j → ¬ Three.SaturatedAt count j → ¬ Three.Dormant j → ¬ Refined.Handled done j →
    Bounds 3 0 18 (edge (flat18.row j)) → JointLimit B 18 (edge (flat18.row j)) → Tree B 18 (flat18.row j)

variable {stop lim size count done j : ℕ}

theorem Remaining.at18 (h : Remaining B stop lim size count done)
    (drop : Stars.Slice degreeSkip noResults 18 0 size)
    (high : Three.Visits 18 (takeRows seven18 count).list)
    (loaded : Restrict.Visits 3 0 18 (takeRows load18 done).list)
    (hi : j < lim) (cap : Bounds 3 0 18 (edge (flat18.row j)))
    (ok : JointLimit B 18 (edge (flat18.row j))) :
    Tree B 18 (flat18.row j) := by
  have weak := cap.budget.forget_one
  by_cases k : j < 2048
  · exact .old (.old (.old (closed_two _ (List.mem_map.mpr ⟨j,List.mem_range.mpr k,rfl⟩) weak)))
  by_cases l : j < 2176
  · exact .old (.old (.old (nearby j (by omega) l weak)))
  by_cases t : 3104 ≤ j ∧ j < 3136
  · exact .old (.old (.old (contest_win j t.1 t.2 weak)))
  by_cases d : Discharged j
  · exact .old (.old (.old (.old ((discharged d weak).prune))))
  by_cases a : Finished size j
  · exact .old (.old (.old (a.plan drop)))
  by_cases b : Three.SaturatedAt count j
  · exact .old (.old (b.plan high cap.budget))
  by_cases c : Three.Dormant j
  · exact .old (.old c.plan)
  by_cases z : Refined.Handled done j
  · exact .old (z.plan loaded cap)
  exact h.output j (by omega) hi t d a b c z cap ok

theorem Remaining.ready (h : Remaining B stop lim size count done)
    (pg : Gate.Slice flat17 (takeRows flat18 lim) 17 0 stop)
    (drop : Stars.Slice degreeSkip noResults 18 0 size)
    (high : Three.Visits 18 (takeRows seven18 count).list)
    (loaded : Restrict.Visits 3 0 18 (takeRows load18 done).list) : Visits B 17 flat17.list :=
  have step : Visits B 18 (takeRows flat18 lim).list :=
    fun _ hx =>
      let ⟨j,hj,eq⟩ := List.mem_map.mp hx
      eq ▸ h.at18 drop high loaded (List.mem_range.mp hj)
  fun _ hx =>
    let ⟨j,hj,eq⟩ := List.mem_map.mp hx
    eq ▸ if u : j < stop then
      fun b _ => Tree.go (by decide) _
        (Or.inl (PruneOpens.ofOpens (pg j (Nat.zero_le _) u b.budget.1))) step
    else h.input j (le_of_not_gt u) (List.mem_range.mp hj)

theorem Remaining.cover (h : Remaining B stop lim size count done)
    (pg : Gate.Slice flat17 (takeRows flat18 lim) 17 0 stop)
    (drop : Stars.Slice degreeSkip noResults 18 0 size)
    (high : Three.Visits 18 (takeRows seven18 count).list)
    (loaded : Restrict.Visits 3 0 18 (takeRows load18 done).list)
    (T : Atlas) (q : ℕ) (elig : Eligible T q) (stack : Stack 22 (relation T))
    (cap : ∀ i, T.degree i ≤ 7) (three : T.fours ≤ 3)
    (sum : T.fours + (Finset.univ.filter fun i => T.degree i=7).card ≤ B)
    (net : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  let ⟨_,eq,proof⟩ := follow (h.ready pg drop high loaded)
    (Path.ofAtlas elig stack (by decide) (Restrict.atlasBounds
      (fun i => (cap i).trans (by decide)) three three (Restrict.zero_eights cap)))
    (by decide) le_rfl (on_atlas sum)
  final_iso elig (fun i => (cap i).trans (by decide)) net eq proof.last

end T22.Split.Joint
#print axioms T22.Split.Joint.Remaining.cover
