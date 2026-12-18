import T22.SplitStarPlan
import T22.SplitSharedCompact

/-! For at most three fours, the real order remains n throughout.
The counter in Budget and Pivot is now n+1. Thus the old budget
bound 26 reads as f+n ≤ 25 and the marker bound as f+n ≤ 23+m. -/
noncomputable section
open T22.Drawing Finset T22.Rank.Labels
open scoped Classical
namespace T22.Split.Layers

variable {G : AdjTable} {x y a b : Vertex} {n : ℕ}

theorem Budget.forget_one (h : Budget G (n+1)) : Budget G n :=
  ⟨h.1,by have := h.2;omega⟩

theorem Pivot.forget_one {count} (h : Pivot count (n+1) G x y) : Pivot count n G x y :=
  ⟨h.endpoint,fun i j z => by have := h.markers i j z;omega⟩

theorem Contractible.merge_three {n : ℕ} (h : Contractible G x y a b)
    (best : Best G x y) (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (high : Budget G (n+1+1)) (hn' : n < 22)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    Budget (merge G x y) (n+1) :=
  have counts := h.change_fours
  have hf := high.2
  ⟨h.merge_limit best m sup sep hn high.1 weight,
   h.pivots.elim (fun e => by omega) fun e =>
    have z : ¬ 0 < fours G := fun p =>
      (h.has_four best m sup sep hn high.1 p).elim
       (fun hx => by have := e.2.1; simp [isFour,hx] at this)
       (fun hy => by have := e.2.2; simp [isFour,hy] at this)
    by omega⟩

theorem Contractible.markers_three {n : ℕ} (h : Contractible G x y a b)
    (best : Best G x y) (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (cap : Budget G (n+1+1)) (small : n < 22) :
    fours (merge G x y) + (n+1) ≤ 24 + isFour (merge G x y) a + isFour (merge G x y) b :=
  have ch := h.charge_markers
  have bound := cap.2
  h.pivots.elim (fun e => by omega) fun e =>
    have z : ¬ 0 < fours G := fun p =>
      (h.has_four best m sup sep hn cap.1 p).elim
       (fun hx => by have := e.2.1; simp [isFour,hx] at this)
       (fun hy => by have := e.2.2; simp [isFour,hy] at this)
    by omega

theorem Contractible.pivot_three (c : Contractible G x y a b)
    (best : Best G x y) (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (cap : Budget G (n+1+1)) (small : n < 22) :
    Pivot (fours (merge G x y)) (n+1) G x y :=
  have eq {i : Vertex} (h : i = a ∨ i = b) : isFour (merge G x y) i = five G i :=
    have ⟨ix,iy,_,_⟩ := c.marker h
    have row := c.row_size ix iy
    by rw [if_pos h] at row; unfold isFour five; split_ifs <;> omega
  have cost := c.markers_three best m sup sep hn cap small
  have base : fours (merge G x y) + (n+1) ≤ 24+five G a+five G b :=
    by simpa only [eq (Or.inl rfl : a=a ∨ a=b),eq (Or.inr rfl : b=a ∨ b=b)] using cost
  ⟨c.four_required best m sup sep hn cap.1,fun i j h =>
    have hi := (c.common i).mp ⟨h.2.1,h.2.2.1⟩
    have hj := (c.common j).mp h.2.2.2
    hi.elim
      (fun ia => hj.elim (fun ja => (h.1 (ia.trans ja.symm)).elim) (fun jb => by rw [ia,jb];exact base))
      (fun ib => hj.elim (fun ja => by rw [ib,ja];omega) (fun jb => (h.1 (ib.trans jb.symm)).elim))⟩

inductive Trace3 : ℕ → AdjTable → Prop where
  | oct {G : AdjTable} (h : Same octahedral G) (cap : Budget G 7) : Trace3 6 G
  | contract {n : ℕ} {H : AdjTable} {u v a b : Vertex}
      (h : Contractible H u v a b) (selected : Best H u v) (cap : Budget H (n+1+1))
      (rule : Pivot (fours (merge H u v)) (n+1) H u v)
      (pairs : Paired (merge H u v))
      (size : (support (merge H u v)).card = n)
      (prev : Trace3 n (merge H u v)) : Trace3 (n+1) H

variable {n : ℕ} {G : AdjTable}

theorem Trace3.ordinary (h : Trace3 n G) : Trail n G := by
  induction h with
  | oct a b => exact .oct a b.forget_one
  | contract c t cap rule pair size _ ih =>
    exact .contract c t cap.forget_one rule.forget_one pair size ih

theorem Trace3.budget (h : Trace3 n G) : Budget G (n+1) :=
  match h with
  | .oct _ d => d
  | .contract _ _ d _ _ _ _ => d

theorem Trace3.pull {q : Graph} (h : Trace3 n G) (s : Same (edge q) G) : Budget (edge q) (n+1) := h.budget.pull s

theorem trace3_mesh (n : ℕ) : ∀ G : AdjTable, Mesh G →
    Linked G (support G) → Separates G → Budget G (n+6+1) →
    (support G).card = n+6 →
    (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card →
    Trace3 (n+6) G := by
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
      Trace3.contract c t cap
        (c.pivot_three t m hc hs (by omega) cap (by
          have := (card_le_univ (support G)).trans_eq (Fintype.card_fin _);omega))
        (c.merge_mesh m).adj ne (ih _ (c.merge_mesh m) (c.merge_conn hc) (c.merge_separates m hs)
        (c.merge_three t m hc hs (by omega) cap (by have := (card_le_univ (support G)).trans_eq (Fintype.card_fin _);omega) hw) ne (c.weight hw))

theorem trace3 {T : Atlas} {q : ℕ} (he : Eligible T q)
    (hconn : Linked (relation T) (support (relation T))) (cap : ∀ i, T.degree i ≤ 8) (four : T.fours ≤ 3) :
    Trace3 22 (relation T) :=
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
  trace3_mesh 16 _ (relation_mesh he.sphere.toRegular he.tri) hconn
    (sphere_separation he.sphere he.tri)
    ⟨fun i => (congrArg Finset.card (relation_hood T i)).trans_le (cap i),by omega⟩ size e

end T22.Split.Layers

#print axioms T22.Split.Layers.trace3
