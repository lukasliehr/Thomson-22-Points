import T22.MomentWideDomain
import T22.MomentCells
import T22.LocalRimAllowed

/-! Ordinary marked domains. Degree four forces every incident edge
to remain a contact. There are no per-label cuts in these cells.
Nonedges use path witnesses and the common-neighbour bound. -/
noncomputable section
namespace T22.Moment.Interval
open Census Rank.Labels Endgame
open scoped RealInnerProductSpace

def regular (q w : ℕ) := allPairs fun i j =>
  if i < j then
    let a := read w i j
    let b := a.shape.band
    if edge q i j then
      (b.n == 3 && b.u == 795) &&
        (b.p == 334978 || (b.p == 475000 && min (Rank.degree q i) (Rank.degree q j) == 4))
    else lowOther q w i j a &&
      (b.u == 475 || (b.u == 435 && Nat.ble (Rank.common q i j) 1) ||
        (b.u == 115 && Rank.common q i j == 0))
  else true

variable {w q : ℕ} {Y : Config} {i j : Vertex}

theorem regular_edge (ok : regular q w) (lt : i < j) (e : edge q i j = true) :
    let b := (read w i j).shape.band
    (b.n = 3 ∧ b.u = 795) ∧
      (b.p = 334978 ∨ b.p = 475000 ∧ min (Rank.degree q i) (Rank.degree q j) = 4) := by
  simpa only [lt,e,if_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] using allPairs_sound ok i j

theorem regular_edge_lo (s : State Y q) (ok : regular q w) (lt : i < j) (e : edge q i j = true) :
    ((read w i j).shape.band.p:ℝ)/1000000 ≤ ⟪Y i,Y j⟫ :=
  (regular_edge ok lt e).2.elim
    (fun h => (show ((read w i j).shape.band.p:ℝ)/1000000 = 0.334978 by norm_num [h]).trans_le
      (s.edgeLo _ _ e))
    (fun h => (show ((read w i j).shape.band.p:ℝ)/1000000 = 0.475 by norm_num [h.1]).trans_le
      (s.full i j lt e h.2))

theorem regular_lower (s : State Y q) (ok : regular q w) : AllLower Y q w :=
  fun i j e => (lt_or_gt_of_ne (Price.different e)).elim
    (fun lt => regular_edge_lo s ok lt e)
    (fun gt => by rw [read_rev,real_inner_comm]; exact
      regular_edge_lo s ok gt ((Rank.edge_swap _ _ _).trans e))

theorem regular_setup (h : Marked.Context Y q) (ok : regular q w) : Marked.Setup Y q w := by
  refine ⟨h,?_⟩
  intro i j lt
  by_cases e : edge q i j = true
  · obtain ⟨hn,hu⟩ := (regular_edge ok lt e).1
    exact ⟨by simpa only [span,Entry.box,Band.lo,hn,if_true] using regular_edge_lo h.s ok lt e,
      (h.s.cap _ _ lt.ne).trans_eq (by norm_num [span,Entry.box,Band.hi,hu])⟩
  · have hh := allPairs_sound ok i j
    simp only [lt,e,if_true,Bool.false_eq_true,if_false,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Nat.ble_eq] at hh
    have hd : DrawingCounts.common Y i j ≤ Rank.common q i j :=
      (Nat.le_add_left _ _).trans_eq (Price.lost_eq h.s _ _)
    refine ⟨lowOther_sound h.s h.c.gaps (regular_lower h.s ok) hh.1,
      nonedge_bound h.s h.c.gaps lt (Bool.eq_false_iff.mpr e) (read w i j).shape.band.u ?_⟩
    rcases hh.2 with (k|k)|k
    · exact Or.inl k
    · exact Or.inr (Or.inl ⟨k.1,hd.trans k.2⟩)
    · exact Or.inr (Or.inr ⟨k.1,Nat.eq_zero_of_le_zero (hd.trans_eq k.2)⟩)

theorem regular_forced (ok : regular q w) : Labelled.Seal.Marked.Forced Y q w := by
  intro i j lt e h
  have bad := (regular_edge ok lt e).1.2
  change (entry (Labelled.Seal.Marked.tag w i j)).band.u = 795 at bad
  rw [h] at bad
  exact (by decide : ¬(entry 22).band.u = 795) bad |>.elim

end T22.Moment.Interval
