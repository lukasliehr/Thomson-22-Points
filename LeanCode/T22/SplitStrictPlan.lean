import T22.SplitStrictMove
import T22.MomentScreen
import T22.SplitAdvance203

/-! Carry the shape of optimal contractions along the entire path.
The earlier 203 transition pages are reused without modification.
Only the 48,417 addresses admitted by the degree screen remain. -/
noncomputable section
namespace T22.Split.Strict
open Restrict (Path Bounds)
open Layers Rank.Labels Drawing Finset

variable {G H : AdjTable} {n q : ℕ} {u v x y : Vertex}

inductive Route : ℕ → AdjTable → Prop where
  | oct {G : AdjTable} (h : Same octahedral G) (cap : Bounds 3 0 6 G) : Route 6 G
  | contract {n : ℕ} {H : AdjTable} {u v a b : Vertex}
      (h : Contractible H u v a b) (selected : Best H u v) (cap : Bounds 3 0 (n+1) H)
      (rule : Pivot (fours (merge H u v)) (n+1) H u v)
      (pairs : Paired (merge H u v)) (size : (support (merge H u v)).card=n)
      (forms : Form H)
      (prev : Route n (merge H u v)) : Route (n+1) H

theorem Route.plain (h : Route n G) : Path 3 0 n G := by
  induction h with
  | oct a b => exact .oct a b
  | contract c t cap rule pair size _ _ ih => exact .contract c t cap rule pair size ih

theorem Route.mesh (n : ℕ) : ∀ G : AdjTable, Mesh G →
    Linked G (support G) → Separates G → Bounds 3 0 (n+6) G →
    (support G).card = n+6 →
    (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card →
    Route (n+6) G := by
  induction n with
  | zero => exact fun _ m _ _ cap hn hw => .oct (Base.identify (Base.six_of_sum m hn hw)) cap
  | succ n ih =>
    intro G m hc hs cap hn hw
    obtain ⟨u,v,a,b,c,t⟩ := m.minimal hc hs (by omega) hw
    have hv : v ∈ support G := mem_support.mpr ⟨_,m.rev c.edge⟩
    have ne : (support (merge G u v)).card = n + 6 := by
      rw [c.merge_support,card_erase_of_mem hv,hn]
      omega
    have hi : n+6 < 22 := by
      have := (card_le_univ (support G)).trans_eq (Fintype.card_fin _)
      omega
    exact .contract c t cap (c.pivot_three t m hc hs (by omega) cap.budget hi)
      (c.merge_mesh m).adj ne (form m hc hs (by omega) cap.budget.1 hw) (ih _ (c.merge_mesh m) (c.merge_conn hc) (c.merge_separates m hs)
        (cap.parent (by decide) c t m hc hs (by omega) hi hw) ne (c.weight hw))

theorem Route.ofAtlas {T : Atlas} (he : Eligible T q) (stack : Stack 22 (relation T))
    (h : Bounds 3 0 22 (relation T)) : Route 22 (relation T) :=
  have s := relation_support he.sphere.toRegular
  have size : (support (relation T)).card = 16 + 6 := by rw [s];decide
  have w : (∑ i ∈ support (relation T), (hood (relation T) i).card) + 12 =
      6 * (support (relation T)).card := by
    rw [s]
    exact (congrArg (· + 12) ((sum_congr rfl (fun i _ =>
      congrArg Finset.card (relation_hood T i))).trans he.darts)).trans
        (by decide : 120 + 12 = 6 * (univ : Finset Label).card)
  Route.mesh 16 _ (relation_mesh he.sphere.toRegular he.tri) stack.linked
    (sphere_separation he.sphere he.tri) h size w


theorem Tree.advance (p : Tree n q) (hn : n < 22) (c : Contractible H u v x y)
    (best : Best H u v) (rule : Pivot (fours (merge H u v)) (n+1) H u v)
    (pair : Paired (merge H u v)) (size : (support (merge H u v)).card = n)
    (same : Same (edge q) (merge H u v)) (t : Route (n+1) H)
    (forms : Form H) (limit : JointLimit 3 (n+1) H) :
    ∃ g, Same (edge g) H ∧ Tree (n+1) g :=
  match p with
  | .old prior =>
    let ⟨g,eq,h⟩ := prior.advance hn c best rule pair size same t.plain limit
    ⟨g,eq,.old h⟩
  | .go _ children opened next =>
    have step : ∃ g, Same (edge g) H ∧ children g :=
      opened.elim (fun h => h.advance hn c best rule size same t.plain.bounds forms limit)
        (fun h => h.advance hn c best rule pair same t.plain.base.budget.forget_one)
    let ⟨g,eq,hg⟩ := step
    ⟨g,eq,next g hg (t.plain.bounds.pull eq) (limit.pull eq)⟩

theorem follow (closed : Visits 17 flat17.list)
    (der : Route n G) (lo : 17 ≤ n) (hi : n ≤ 22) (limit : JointLimit 3 n G) :
    ∃ t, Same (edge t) G ∧ Tree n t :=
  have start {m : ℕ} {H : AdjTable} (eq : 17=m) (p : Route m H) (ok : JointLimit 3 m H) :
      ∃ t, Same (edge t) H ∧ Tree m t :=
    let ⟨t,ht,same⟩ := priority17 _ (eq.symm ▸ p.plain.base.ordinary.preferred)
    ⟨t,same,eq ▸ closed t ht (eq.symm ▸ p.plain.bounds.pull same) (eq.symm ▸ ok.pull same)⟩
  by
    induction der with
    | oct h cap => omega
    | @contract n H i j a b c selected cap rule pair size forms prev ih =>
      exact if x : 17 ≤ n then
        have mark := c.joint_rule hi (Refined.lowerSeven cap) rule limit
        let ⟨g,hg,checked⟩ := ih x (by omega) mark.bound
        checked.advance hi c selected rule pair size hg
          (.contract c selected cap rule pair size forms prev) forms limit
      else start (by omega) (.contract c selected cap rule pair size forms prev) limit

theorem Tree.last (h : Tree 22 q) : Tail 8 22 q :=
  match h with
  | .old p => p.last
  | .go hn _ _ _ => False.elim ((lt_irrefl _) hn)

def Remaining : Prop :=
  ∀ j, j < 399540 → Filter18.allowed j → Bounds 3 0 18 (edge (flat18.row j)) →
    JointLimit 3 18 (edge (flat18.row j)) → Tree 18 (flat18.row j)

theorem Remaining.input (h : Remaining) : Visits 17 flat17.list :=
  have step : Visits 18 (takeRows flat18 399540).list :=
    fun _ hx =>
      let ⟨j,hj,eq⟩ := List.mem_map.mp hx
      have ju : j < 399540 := List.mem_range.mp hj
      eq ▸ fun cap lim =>
        (Filter18.admission j ju cap lim).elim
          (fun a => h j ju a cap lim) (fun a => a.elim
            (fun t => .old (t.tree cap)) (fun t => .old (.old (.old t.plan))))
  fun _ hx =>
    let ⟨j,hj,eq⟩ := List.mem_map.mp hx
    eq ▸ fun b _ => Tree.go (by decide) _
      (Or.inl (Opens.prior (PruneOpens.ofOpens
        (through203 j (Nat.zero_le _) (List.mem_range.mp hj) b.budget.1)))) step

theorem finish (h : Remaining)
    (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (cap : ∀ i, T.degree i ≤ 7) (three : T.fours ≤ 3)
    (sum : T.fours + (Finset.univ.filter fun i => T.degree i=7).card ≤ 3)
    (net : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  let ⟨_,eq,proof⟩ := follow h.input
    (Route.ofAtlas elig stack (Restrict.atlasBounds
      (fun i => (cap i).trans (by decide)) three three (Restrict.zero_eights cap)))
    (by decide) le_rfl (on_atlas sum)
  final_iso elig (fun i => (cap i).trans (by decide)) net eq proof.last

end T22.Split.Strict
#print axioms T22.Split.Strict.finish
