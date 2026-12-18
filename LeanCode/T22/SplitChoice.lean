import T22.SplitCap
import T22.SplitTail

/-! All intermediate parents in a priority contraction can be chosen
to have degree at most eight. Use this property before opening the
individual split records. -/
noncomputable section
open T22.Drawing Finset T22.Rank.Labels
open scoped Classical
namespace T22.Split.Layers

inductive Pruned : ℕ → AdjTable → Prop where
  | oct {G : AdjTable} (h : Same octahedral G) (cap : Limited G) : Pruned 6 G
  | contract {n : ℕ} {H : AdjTable} {u v a b : Vertex}
      (h : Contractible H u v a b) (selected : Best H u v) (cap : Limited H)
      (size : (support (merge H u v)).card = n)
      (prev : Pruned n (merge H u v)) : Pruned (n+1) H

variable {n : ℕ} {G : AdjTable}

theorem Pruned.preferred (h : Pruned n G) : Preferred n G := by
  induction h with
  | oct a _ => exact .oct a
  | contract c e _ size _ ih => exact .contract c e size ih

theorem Pruned.limited (h : Pruned n G) : Limited G :=
  match h with
  | .oct _ d => d
  | .contract _ _ d _ _ => d

theorem Pruned.pull {q : Graph} (h : Pruned n G) (s : Same (edge q) G) : Limited (edge q) :=
  let ⟨p,e⟩ := s
  fun i => (degree_rename (p := p) e i).trans_le (h.limited _)

theorem choose_mesh (n : ℕ) : ∀ G : AdjTable, Mesh G →
    Linked G (support G) → Separates G → Limited G →
    (support G).card = n+6 →
    (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card →
    Pruned (n+6) G := by
  induction n with
  | zero => exact fun _ m _ _ cap hn hw => .oct (Base.identify (Base.six_of_sum m hn hw)) cap
  | succ n ih =>
    intro G m hc hs cap hn hw
    exact
      let ⟨u,v,a,b,c,t⟩ := m.minimal hc hs (by omega) hw
      have hv : v ∈ support G := mem_support.mpr ⟨_,m.rev c.edge⟩
      have ne : (support (merge G u v)).card = n + 6 := by
        rw [c.merge_support,card_erase_of_mem hv,hn]
        omega
      Pruned.contract c t cap ne (ih _ (c.merge_mesh m) (c.merge_conn hc) (c.merge_separates m hs)
        (c.merge_limit t m hc hs (by omega) cap hw) ne (c.weight hw))

theorem select_mesh {T : Atlas} {q : ℕ} (he : Eligible T q)
    (hconn : Linked (relation T) (support (relation T))) (cap : ∀ i, T.degree i ≤ 8) :
    Pruned 22 (relation T) :=
  have s := relation_support he.sphere.toRegular
  have size : (support (relation T)).card = 16 + 6 := by rw [s];decide
  have e : (∑ i ∈ support (relation T), (hood (relation T) i).card) + 12 =
      6 * (support (relation T)).card := by
    rw [s]
    exact (congrArg (· + 12) ((sum_congr rfl (fun i _ =>
      congrArg Finset.card (relation_hood T i))).trans he.darts)).trans
        (by decide : 120 + 12 = 6 * (univ : Finset Label).card)
  choose_mesh 16 _ (relation_mesh he.sphere.toRegular he.tri) hconn
    (sphere_separation he.sphere he.tri)
    (fun i => (congrArg Finset.card (relation_hood T i)).trans_le (cap i)) size e

end T22.Split.Layers

#print axioms T22.Split.Layers.select_mesh
