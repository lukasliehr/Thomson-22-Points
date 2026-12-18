import T22.MomentBands

/-! Combine attained edge statuses with the simultaneous real cuts.
A forced weak spoke deletes a common contact even when its other
incident edge is itself part of the unknown assignment. -/
noncomputable section
namespace T22.Moment.Interval
open Census Endgame Rank.Labels
open scoped RealInnerProductSpace

structure Route where
  shape : Entry
  i : Vertex
  j : Vertex
  low : ℕ
  high : ℕ
  lost : Vertex

def see (m : Mesh) (idx : List ℕ) (p : ℕ) (i j : Vertex) (tag : ℕ) :=
  idx.contains p &&
    (stamp m (Equiv.refl _) p == some ((min i j,max i j),tag))

def forced (m : Mesh) (idx : List ℕ) (p : ℕ) (i j : Vertex) :=
  see m idx p i j 0

variable {Y : Config} {r : Row} {b : Bool} {m : Mesh} {idx : List ℕ}
    {p tag : ℕ} {i j k : Vertex} {c : Condition}

theorem seen (h : ∀ x ∈ idx, (marking m Y).getD x false = b)
    (ok : see m idx p i j tag = true) : test Y ((i,j),tag) = b :=
  have hp := (Bool.and_eq_true _ _).mp ok
  have h1 := stamp_eval m Y (Equiv.refl _) p
  have h2 := h p (List.contains_iff_mem.mp hp.1)
  have he := eq_of_beq hp.2
  have e : readSlot Y (stamp m (Equiv.refl _) p) = b := h1.trans h2
  (transfer_test Y (Equiv.refl _) ((i,j),tag)).symm.trans
    ((congrArg (readSlot Y) he.symm).trans e)

theorem isInserted (h : Holds (marking m Y) c)
    (ok : forced m c.inserted p i j = true) : ⟪Y i,Y j⟫ < 0.475 :=
  of_decide_eq_true (seen h.1 ok)

theorem isContact (h : Holds (marking m Y) c)
    (ok : forced m c.fixed p i j = true) : 0.475 ≤ ⟪Y i,Y j⟫ :=
  le_of_not_gt (of_decide_eq_false (seen h.2.1 ok))

theorem atLeast (h : Holds (marking m Y) c)
    (ok : see m c.inserted p i j (tag+1) = true) :
    (tag:ℝ) ≤ 1000 * ⟪Y i,Y j⟫ :=
  of_decide_eq_true (seen h.1 ok)

theorem atMost (h : Holds (marking m Y) c)
    (ok : see m c.fixed p i j (tag+1) = true) :
    1000 * ⟪Y i,Y j⟫ ≤ (tag:ℝ) :=
  le_of_not_ge (of_decide_eq_false (seen h.2.1 ok))

def erased (r : Row) (c : Condition) (k : Vertex) (p : ℕ) (i j : Vertex) :=
  edge (graph r) i k && edge (graph r) j k &&
    (forced r.mesh c.inserted p i k || forced r.mesh c.inserted p j k)

theorem lost (s : State Y (graph r)) (h : Holds (marking r.mesh Y) c)
    (ok : erased r c k p i j = true) :
    DrawingCounts.common Y i j + 1 ≤ Rank.common (graph r) i j :=
  have e := (Bool.and_eq_true _ _).mp ok
  have ik := ((Bool.and_eq_true _ _).mp e.1).1
  have jk := ((Bool.and_eq_true _ _).mp e.1).2
  have f : k ∈ Price.lostSet (graph r) (Price.actual Y (graph r)) i j :=
    Price.mem_lost.mpr ⟨(Rank.edge_swap _ _ _).trans ik, (Rank.edge_swap _ _ _).trans jk,
      ((Bool.or_eq_true _ _).mp e.2).elim
        (fun z => Or.inl (Price.reverse.mp (Price.inserted.mpr ⟨ik,isInserted h z⟩)))
        (fun z => Or.inr (Price.reverse.mp (Price.inserted.mpr ⟨jk,isInserted h z⟩)))⟩
  have hn : 1 ≤ Price.lost (graph r) (Price.actual Y (graph r)) i j :=
    Finset.card_pos.mpr ⟨k,f⟩
  (Nat.add_le_add_left hn _).trans_eq ((add_comm _ _).trans (Price.lost_eq s _ _))

def lowerEdge (r : Row) (c : Condition) (a : Route) (i j : Vertex) : Bool :=
  let n := a.shape.band.p
  n == 334978 ||
    (n == 475000 && ((min (Rank.degree (graph r) i) (Rank.degree (graph r) j) == 4) ||
       forced r.mesh c.fixed a.low i j)) ||
    (n == 515000 && erased r c a.i a.low i j) ||
    (n == 1000*(n/1000) && see r.mesh c.inserted a.low i j (n/1000+1))

def upperEdge (r : Row) (c : Condition) (a : Route) (i j : Vertex) : Bool :=
  let n := a.shape.band.u
  n == 795 || (n == 475 && forced r.mesh c.inserted a.high i j) ||
    see r.mesh c.fixed a.high i j (n+1)

theorem upper_sound {a : Route} (s : State Y (graph r))
    (h : Holds (marking r.mesh Y) c) (lt : i < j)
    (ok : upperEdge r c a i j = true) : ⟪Y i,Y j⟫ ≤ a.shape.band.hi := by
  simp only [upperEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.elim (fun t => t.elim
    (fun u => (s.cap _ _ lt.ne).trans_eq (by norm_num [Band.hi,u]))
    (fun ⟨u,f⟩ => (isInserted h f).le.trans_eq (by norm_num [Band.hi,u])))
    fun t => (le_div_iff₀ (by norm_num : (0:ℝ) < 1000)).mpr
      ((mul_comm _ _).trans_le (atMost h t))

theorem lower_sound {a : Route} (s : State Y (graph r)) (hg : Drawing.Gaps Y)
    (h : Holds (marking r.mesh Y) c) (lt : i < j) (e : edge (graph r) i j = true)
    (ok : lowerEdge r c a i j = true) : (a.shape.band.p:ℝ)/1000000 ≤ ⟪Y i,Y j⟫ := by
  simp only [lowerEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.elim
    (fun t => t.elim
      (fun w => w.elim
        (fun u => (show (a.shape.band.p:ℝ)/1000000 = 0.334978 by norm_num [u]).trans_le
          (s.edgeLo _ _ e))
        (fun ⟨u,f⟩ => (show (a.shape.band.p:ℝ)/1000000 = 0.475 by norm_num [u]).trans_le
          (f.elim (s.full i j lt e) (isContact h))))
      (fun ⟨u,f⟩ =>
        have hc := lost s h f
        have he := s.adj i j lt e
        have h₁ := (Bool.and_eq_true _ _).mp f
        have hik := ((Bool.and_eq_true _ _).mp h₁.1).1
        have hjk := ((Bool.and_eq_true _ _).mp h₁.1).2
        have ht : 0.475 ≤ ⟪Y i,Y j⟫ :=
          ((Bool.or_eq_true _ _).mp h₁.2).elim
            (fun v => s.independent i _ j hik e ((Rank.edge_swap _ _ _).trans hjk) (isInserted h v))
            (fun v => (s.independent j _ i hjk ((Rank.edge_swap _ _ _).trans e)
              ((Rank.edge_swap _ _ _).trans hik) (isInserted h v)).trans_eq (real_inner_comm _ _))
        (show (a.shape.band.p:ℝ)/1000000 = 0.515 by norm_num [u]).trans_le
          (hg.single_rim (DrawingCounts.mem_neighbors.mpr ⟨lt.ne.symm,ht⟩) (by omega)).le))
    (fun ⟨u,f⟩ =>
      have eq : (a.shape.band.p:ℝ) = 1000 * ((a.shape.band.p/1000:ℕ):ℝ) :=
        by exact_mod_cast u
      by linarith only [atLeast h f,eq])

end T22.Moment.Interval
