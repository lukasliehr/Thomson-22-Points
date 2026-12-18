import T22.SplitEighth
import T22.SplitThreePlan

/-! Optional refinements of the geometric inputs. Any separately
established bound on the number of eights, including zero, is inherited
by every selected parent. An extra count bound can be used simultaneously.
No stronger geometric inequality is postulated here. -/
noncomputable section
namespace T22.Split.Restrict
open Layers Rank.Labels Drawing Finset

structure Bounds (f e n : ℕ) (G : AdjTable) : Prop where
  budget : Layers.Budget G (n+1)
  few : fours G+n ≤ 22+f
  tall : eights G ≤ e

variable {f e n q : ℕ} {G H : AdjTable} {x y a b : Vertex}

theorem Bounds.pull (h : Bounds f e n G) (s : Same H G) :
    Bounds f e n H := by
  have hb := h.budget.pull s
  obtain ⟨p,w⟩ := s
  have eq (i) := degree_rename w i
  have few : fours H = fours G := (T22.Split.counts (σ:=p)
    (f:=fun i => (hood H i).card) (t:=fun i => (hood G i).card) eq).1
  have high : eights H = eights G := by
    rw [←flags8,←flags8]
    simp only [eighth,eq]
    exact Equiv.sum_comp p (fun i => if (hood G i).card = 8 then 1 else (0:ℕ))
  exact ⟨hb,by rw [few];exact h.few,high.trans_le h.tall⟩

theorem Bounds.parent (h : Bounds f e (n+1) G) (one : 1 ≤ f)
    (c : Contractible G x y a b) (best : Best G x y) (m : Mesh G)
    (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (hi : n < 22)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    Bounds f e n (merge G x y) :=
  have ch := c.change_fours
  have t := h.few
  ⟨c.merge_three best m sup sep hn h.budget hi weight,
   c.pivots.elim (fun z => by omega) fun z =>
     have zero : ¬ 0 < fours G := fun pos =>
       (c.has_four best m sup sep hn h.budget.1 pos).elim
        (fun hx => by have := z.2.1; simp [isFour,hx] at this)
        (fun hy => by have := z.2.2; simp [isFour,hy] at this)
     by omega,
   (c.eights_mono best m sup sep hn h.budget.1 weight).trans h.tall⟩

inductive Path (f e : ℕ) : ℕ → AdjTable → Prop where
  | oct {G : AdjTable} (h : Same octahedral G) (cap : Bounds f e 6 G) : Path f e 6 G
  | contract {n : ℕ} {H : AdjTable} {u v a b : Vertex}
      (h : Contractible H u v a b) (selected : Best H u v) (cap : Bounds f e (n+1) H)
      (rule : Pivot (fours (merge H u v)) (n+1) H u v)
      (pairs : Paired (merge H u v))
      (size : (support (merge H u v)).card = n)
      (prev : Path f e n (merge H u v)) : Path f e (n+1) H

theorem Path.base (h : Path f e n G) : Trace3 n G := by
  induction h with
  | oct a cap => exact .oct a cap.budget
  | contract c best cap rule pair size _ ih =>
    exact .contract c best cap.budget rule pair size ih

theorem Path.bounds (h : Path f e n G) : Bounds f e n G :=
  match h with
  | .oct _ b => b
  | .contract _ _ b _ _ _ _ => b

theorem Path.mesh (one : 1 ≤ f) (n : ℕ) : ∀ G : AdjTable, Mesh G →
    Linked G (support G) → Separates G → Bounds f e (n+6) G →
    (support G).card = n+6 →
    (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card →
    Path f e (n+6) G := by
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
      (c.merge_mesh m).adj ne (ih _ (c.merge_mesh m) (c.merge_conn hc) (c.merge_separates m hs)
        (cap.parent one c t m hc hs (by omega) hi hw) ne (c.weight hw))

theorem Path.ofAtlas {T : Atlas} (he : Eligible T q) (stack : Stack 22 (relation T))
    (one : 1 ≤ f) (h : Bounds f e 22 (relation T)) : Path f e 22 (relation T) :=
  have s := relation_support he.sphere.toRegular
  have size : (support (relation T)).card = 16 + 6 := by rw [s];decide
  have w : (∑ i ∈ support (relation T), (hood (relation T) i).card) + 12 =
      6 * (support (relation T)).card := by
    rw [s]
    exact (congrArg (· + 12) ((sum_congr rfl (fun i _ =>
      congrArg Finset.card (relation_hood T i))).trans he.darts)).trans
        (by decide : 120 + 12 = 6 * (univ : Finset Label).card)
  Path.mesh one 16 _ (relation_mesh he.sphere.toRegular he.tri) stack.linked
    (sphere_separation he.sphere he.tri) h size w

theorem atlasBounds {T : Atlas} (cap : ∀ i, T.degree i ≤ 8)
    (three : T.fours ≤ 3) (few : T.fours ≤ f) (tall : eights (relation T) ≤ e) :
    Bounds f e 22 (relation T) := by
  have cf : fours (relation T) = T.fours := by
    exact card_bij (fun i _ => i)
      (fun i hi => mem_filter.mpr ⟨mem_univ _,
        (congrArg Finset.card (relation_hood T i)).symm.trans (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ x => x)
      (fun i hi => ⟨i,mem_filter.mpr ⟨mem_univ _,
        (congrArg Finset.card (relation_hood T i)).trans (mem_filter.mp hi).2⟩,rfl⟩)
  exact ⟨⟨fun i => (congrArg Finset.card (relation_hood T i)).trans_le (cap i),by omega⟩,
    by omega,tall⟩

theorem zero_eights {T : Atlas} (cap : ∀ i, T.degree i ≤ 7) : eights (relation T) ≤ 0 := by
  rw [← flags8]
  refine le_of_eq (sum_eq_zero fun i _ => ?_)
  have lt := (congrArg Finset.card (relation_hood T i)).trans_le (cap i)
  exact if_neg (by omega)

end T22.Split.Restrict
#print axioms T22.Split.Restrict.Path.ofAtlas
#print axioms T22.Split.Restrict.zero_eights
