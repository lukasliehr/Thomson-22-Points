import T22.MomentGate

/-! The route for an ordered pair specifies a band, up to two common
neighbors, and the bit positions cited for cuts and forced insertions.
A second path bound uses the fact that adjacent common neighbors and
each endpoint form a triangle, whose rim loses one contact. -/
noncomputable section
namespace T22.Moment.Interval
open Census Endgame Rank.Labels CAP
open scoped RealInnerProductSpace

def read (w : ℕ) (i j : Vertex) : Route :=
  let k := (min i.val j.val) + (max i.val j.val)*22
  let d := slot 40 w k
  ⟨entry (slot 6 d 0),vertex (slot 5 (d >>> 6) 0),vertex (slot 5 (d >>> 6) 1),
   slot 7 (d >>> 16) 0,slot 7 (d >>> 16) 1,vertex (slot 5 (d >>> 30) 0)⟩

theorem read_rev (w : ℕ) (i j : Vertex) : read w i j = read w j i := by
  simp only [read, min_comm i.val j.val,max_comm i.val j.val]

def span (w : ℕ) : Domain := fun i j => (read w i j).shape.box

def path (g : ℕ) (i j k : Vertex) : Bool := edge g i k && edge g j k

def pathSum (w : ℕ) (i j k : Vertex) :=
  (read w i k).shape.band.p + (read w j k).shape.band.p

def lowOther (g w : ℕ) (i j : Vertex) (a : Route) : Bool :=
  let n := a.shape.band.n
  let p := a.shape.band.p
  (n == 0 && p == 0) ||
  (path g i j a.i && (
    (n == 1 && Nat.ble p (pathSum w i j a.i)) ||
    (n == 2 && a.i != a.j && path g i j a.j &&
      (Nat.ble p (pathSum w i j a.i + pathSum w i j a.j) ||
       (edge g a.i a.j && Nat.ble p 1699956)))))

def highOther (r : Row) (c : Condition) (i j : Vertex) (a : Route) : Bool :=
  let u := a.shape.band.u
  let n := Rank.common (graph r) i j
  u == 475 || ((u == 435 || u == 115) &&
    (Nat.ble n (if u == 435 then 1 else 0) ||
     (Nat.ble n (if u == 435 then 2 else 1) && erased r c a.lost a.high i j)))

def check (r : Row) (c : Condition) (w : ℕ) : Bool :=
  allPairs fun i j =>
    if i < j then
      let a := read w i j
      if edge (graph r) i j then
        a.shape.band.n == 3 && lowerEdge r c a i j && upperEdge r c a i j
      else lowOther (graph r) w i j a && highOther r c i j a
    else true

variable {Y : Config} {r : Row} {w : ℕ} {i j k : Vertex} {c : Condition} {a : Route}

theorem highOther_sound (s : State Y (graph r)) (hg : Drawing.Gaps Y)
    (h : Holds (marking r.mesh Y) c) (lt : i < j) (e : edge (graph r) i j = false)
    (ok : highOther r c i j a = true) : ⟪Y i,Y j⟫ ≤ a.shape.band.hi := by
  simp only [highOther,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] at ok
  exact nonedge_bound s hg lt e _ (ok.imp_right fun ⟨hu,hh⟩ =>
    have hd : DrawingCounts.common Y i j ≤ Rank.common (graph r) i j :=
      (Nat.le_add_left _ _).trans_eq (Price.lost_eq s _ _)
    hh.elim (fun he => by split at he <;> omega)
      (fun ⟨he,hl⟩ => have := lost s h hl; by split at he <;> omega))

theorem edge_sound (s : State Y (graph r)) (hg : Drawing.Gaps Y)
    (h : Holds (marking r.mesh Y) c) (ok : check r c w = true)
    (lt : i < j) (e : edge (graph r) i j = true) :
    let d := (read w i j).shape.band
    d.n = 3 ∧ (d.p:ℝ)/1000000 ≤ ⟪Y i,Y j⟫ ∧ ⟪Y i,Y j⟫ ≤ d.hi :=
  have hh := allPairs_sound ok i j
  by
    simp only [lt,e,if_true,Bool.and_eq_true,beq_iff_eq] at hh
    exact ⟨hh.1.1,lower_sound s hg h lt e hh.1.2,upper_sound s h lt hh.2⟩

def AllLower (Y : Config) (g w : ℕ) := ∀ i j, edge g i j = true →
  ((read w i j).shape.band.p:ℝ)/1000000 ≤ ⟪Y i,Y j⟫

theorem all_lower (s : State Y (graph r)) (hg : Drawing.Gaps Y)
    (h : Holds (marking r.mesh Y) c) (ok : check r c w = true) :
    AllLower Y (graph r) w :=
  fun i j e => (lt_or_gt_of_ne (Price.different e)).elim
    (fun lt => (edge_sound s hg h ok lt e).2.1)
    (fun gt => by rw [read_rev,real_inner_comm]; exact
      (edge_sound s hg h ok gt ((Rank.edge_swap _ _ _).trans e)).2.1)

variable {g : ℕ} {l : Vertex}

theorem path_sum_le (h : AllLower Y g w) (e : path g i j k = true) :
    (pathSum w i j k:ℝ)/1000000 ≤ ⟪Y i,Y k⟫ + ⟪Y j,Y k⟫ :=
  let ⟨u,v⟩ := (Bool.and_eq_true _ _).mp e
  by simpa only [pathSum,Nat.cast_add,add_div] using! add_le_add (h _ _ u) (h _ _ v)

theorem adjacent_lower (s : State Y g) (hg : Drawing.Gaps Y)
    (a : path g i j k = true) (b : path g i j l = true) (c : edge g k l = true) :
    1.699956 ≤ (⟪Y i,Y k⟫ + ⟪Y j,Y k⟫) + (⟪Y i,Y l⟫ + ⟪Y j,Y l⟫) :=
  let ⟨u,v⟩ := (Bool.and_eq_true _ _).mp a
  let ⟨x,y⟩ := (Bool.and_eq_true _ _).mp b
  by linarith only [triangle_sum s hg u x c,triangle_sum s hg v y c]

theorem lowOther_sound (s : State Y g) (hg : Drawing.Gaps Y)
    (hh : AllLower Y g w) (ok : lowOther g w i j a = true) :
    a.shape.band.lo ≤ ⟪Y i,Y j⟫ := by
  simp only [lowOther,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Nat.ble_eq] at ok
  exact ok.elim (fun ⟨e,h⟩ =>
      by simpa [Band.lo, e, h, Price.pathMin] using! Rank.gram_lower s.minimal.1 i j)
    (fun ⟨a₁,f⟩ => f.elim (fun ⟨e,u⟩ =>
      have lb := (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr u)
        (by norm_num : (0:ℝ) ≤ 1000000)).trans (path_sum_le hh a₁)
      by simpa [Band.lo,e] using! one_path s _ lb)
    (fun ⟨⟨⟨e,ne⟩,a₂⟩,u⟩ =>
      have lb : (a.shape.band.p:ℝ)/1000000 ≤ (⟪Y i,Y a.i⟫ + ⟪Y j,Y a.i⟫) +
          (⟪Y i,Y a.j⟫ + ⟪Y j,Y a.j⟫) :=
        u.elim
          (fun z =>
            have t := Nat.cast_le (α := ℝ) |>.mpr z
            by rw [Nat.cast_add] at t; linarith only [t,path_sum_le hh a₁,path_sum_le hh a₂])
          (fun ⟨z,k⟩ =>
            have t : (a.shape.band.p:ℝ) ≤ 1699956 := by exact_mod_cast k
            by linarith only [t,adjacent_lower s hg a₁ a₂ z])
      by simpa [Band.lo,e] using! two_paths s _ ne lb))

theorem certified (s : State Y (graph r)) (hg : Drawing.Gaps Y)
    (h : Holds (marking r.mesh Y) c) (ok : check r c w = true) :
    Covered (span w) Y :=
  fun i j lt =>
    if he : edge (graph r) i j = true then
      have ⟨hn,hl,hu⟩ := edge_sound s hg h ok lt he
      ⟨by simpa only [span,Entry.box,Band.lo,hn,if_true] using hl,hu⟩
    else
      have hh := allPairs_sound ok i j
      have hd : lowOther (graph r) w i j (read w i j) = true ∧
          highOther r c i j (read w i j) = true :=
        by simpa only [lt,if_true,he,Bool.false_eq_true,if_false,Bool.and_eq_true] using hh
      ⟨lowOther_sound s hg (all_lower s hg h ok) hd.1,
       highOther_sound s hg h lt (Bool.eq_false_iff.mpr he) hd.2⟩

end T22.Moment.Interval
