import T22.SplitFour
import T22.SplitTail

/-! All intermediate parents in a priority contraction can be chosen
to have degree at most eight. Use this property before opening the
individual split records. -/
noncomputable section
open T22.Drawing Finset T22.Rank.Labels
open scoped Classical
namespace T22.Split.Layers

theorem Budget.pull {G H : AdjTable} {n : ℕ} (b : Budget G n)
    (s : Same H G) : Budget H n :=
  let ⟨p,e⟩ := s
  have d := degree_rename (p:=p) e
  have eq : fours H = fours G :=
    (T22.Split.counts (σ:=p) (f := fun i => (hood H i).card)
      (t := fun i => (hood G i).card) d).1
  ⟨fun i => (d i).trans_le (b.1 _),(congrArg (· + n) eq).trans_le b.2⟩


inductive Trimmed : ℕ → AdjTable → Prop where
  | oct {G : AdjTable} (h : Same octahedral G) (cap : Budget G 6) : Trimmed 6 G
  | contract {n : ℕ} {H : AdjTable} {u v a b : Vertex}
      (h : Contractible H u v a b) (selected : Best H u v) (cap : Budget H (n+1))
      (size : (support (merge H u v)).card = n)
      (prev : Trimmed n (merge H u v)) : Trimmed (n+1) H

variable {n : ℕ} {G : AdjTable}

theorem Trimmed.preferred (h : Trimmed n G) : Preferred n G := by
  induction h with
  | oct a _ => exact .oct a
  | contract c e _ size _ ih => exact .contract c e size ih

theorem Trimmed.budget (h : Trimmed n G) : Budget G n :=
  match h with
  | .oct _ d => d
  | .contract _ _ d _ _ => d

theorem Trimmed.pull {q : Graph} (h : Trimmed n G) (s : Same (edge q) G) : Budget (edge q) n := h.budget.pull s

theorem trim_mesh (n : ℕ) : ∀ G : AdjTable, Mesh G →
    Linked G (support G) → Separates G → Budget G (n+6) →
    (support G).card = n+6 →
    (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card →
    Trimmed (n+6) G := by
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
      Trimmed.contract c t cap ne (ih _ (c.merge_mesh m) (c.merge_conn hc) (c.merge_separates m hs)
        (c.merge_budget t m hc hs (by omega) cap (by have := (card_le_univ (support G)).trans_eq (Fintype.card_fin _);omega) hw) ne (c.weight hw))

theorem trimmed {T : Atlas} {q : ℕ} (he : Eligible T q)
    (hconn : Linked (relation T) (support (relation T))) (cap : ∀ i, T.degree i ≤ 8) (four : T.fours ≤ 4) :
    Trimmed 22 (relation T) :=
  have s := relation_support he.sphere.toRegular
  have size : (support (relation T)).card = 16 + 6 := by rw [s];decide
  have e : (∑ i ∈ support (relation T), (hood (relation T) i).card) + 12 =
      6 * (support (relation T)).card := by
    rw [s]
    exact (congrArg (· + 12) ((sum_congr rfl (fun i _ =>
      congrArg Finset.card (relation_hood T i))).trans he.darts)).trans
        (by decide : 120 + 12 = 6 * (univ : Finset Label).card)
  have cf : fours (relation T) = T.fours := by
    exact card_bij (fun i _ => i)
      (fun i hi => mem_filter.mpr ⟨mem_univ _,
        (congrArg Finset.card (relation_hood T i)).symm.trans (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ e => e)
      (fun i hi => ⟨i,mem_filter.mpr ⟨mem_univ _,
        (congrArg Finset.card (relation_hood T i)).trans (mem_filter.mp hi).2⟩,rfl⟩)
  trim_mesh 16 _ (relation_mesh he.sphere.toRegular he.tri) hconn
    (sphere_separation he.sphere he.tri)
    ⟨fun i => (congrArg Finset.card (relation_hood T i)).trans_le (cap i),by omega⟩ size e

end T22.Split.Layers

#print axioms T22.Split.Layers.trimmed
