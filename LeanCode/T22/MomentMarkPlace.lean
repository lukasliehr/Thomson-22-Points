import T22.MomentMarkNonneg

/-! Coordinate and frame binding of a four-point witness. Equal tests
may be placed on several labelled hinges; every placement is verified. -/
noncomputable section
namespace T22.Moment.MarkCharge
open T22.Six QuadCharge
open T22.Labelled (Label)
open T22.Labelled.Seal.Marked (segment_swap tag valid_axis)
open scoped RealInnerProductSpace

def vector (w : ℕ) (Y : Config) (h : Frame) : Vector6 :=
  ![coord w Y h.i h.j, coord w Y h.i h.k, coord w Y h.i h.l,
    coord w Y h.j h.k, coord w Y h.j h.l, coord w Y h.k h.l]

def points (r : Frame) (Y : Config) : Quad := ![Y r.i,Y r.j,Y r.k,Y r.l]

def Fits (w q a : ℕ) (r : Frame) : Bool :=
  Strong.face q r.i r.j r.k && Strong.face q r.i r.j r.l && r.k != r.l &&
    CAP.slot 6 a 0 == tag w r.i r.j &&
    CAP.slot 6 a 1 == tag w r.i r.k &&
    CAP.slot 6 a 2 == tag w r.i r.l &&
    CAP.slot 6 a 3 == tag w r.j r.k &&
    CAP.slot 6 a 4 == tag w r.j r.l &&
    CAP.slot 6 a 5 == tag w r.k r.l

variable {q w a : ℕ} {Y : Config} {i j : Label} {x : Vector6} {r : Frame}

theorem axis_value {d : Fin 6} (e : CAP.slot 6 a d.val = tag w i j)
    (h : x d = coord w Y i j) :
    Value x (axis a d) ⟪Y i,Y j⟫ := by
  unfold axis
  rw [e]
  obtain ⟨hd,hm,hr⟩ := valid_axis (tag w i j)
  apply ((Value.rat _ _ hd).plus ((Value.rat _ _ hd).times (Value.var d))).congr
  rw [hm,hr,h]
  let s := Labelled.Seal.Marked.segment w i j
  change (s.lo+s.hi)/2+(s.hi-s.lo)/2*s.coord ⟪Y i,Y j⟫ = _
  have ne := (sub_pos.mpr s.ordered).ne'
  have hk : (s.hi-s.lo)*s.coord ⟪Y i,Y j⟫ = 2*⟪Y i,Y j⟫-s.lo-s.hi := mul_div_cancel₀ _ ne
  linarith only [hk]

theorem cube (s : Marked.Setup Y q w) (ne : i ≠ j) :
    |coord w Y i j| ≤ 1 := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact (Labelled.Seal.Marked.segment w i j).cube (s.domain i j h)
  · rw [coord_swap]
    exact (Labelled.Seal.Marked.segment w j i).cube (s.domain j i h)

structure Geom (w q a : ℕ) (Y : Config) (r : Frame) : Prop where
  setup : Marked.Setup Y q w
  first : Strong.face q r.i r.j r.k = true
  second : Strong.face q r.i r.j r.l = true
  ne : r.k ≠ r.l
  cube : Cube (vector w Y r)
  rep : Represents (vector w Y r) (gram a) (points r Y)

theorem geometry (s : Marked.Setup Y q w) (f : Fits w q a r) : Geom w q a Y r := by
  simp only [Fits,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hk,hl⟩,ne⟩,e0⟩,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩ := f
  refine ⟨s,hk,hl,ne,?_,?_⟩
  · simp only [Strong.face,Bool.and_eq_true] at hk hl
    intro d
    fin_cases d
    · exact cube s (Price.different hk.1.1)
    · exact cube s (Price.different hk.1.2)
    · exact cube s (Price.different hl.1.2)
    · exact cube s (Price.different hk.2)
    · exact cube s (Price.different hl.2)
    · exact cube s ne
  · have h0 := axis_value (Y:=Y) (x:=vector w Y r) (d:=0) e0 rfl
    have h1 := axis_value (Y:=Y) (x:=vector w Y r) (d:=1) e1 rfl
    have h2 := axis_value (Y:=Y) (x:=vector w Y r) (d:=2) e2 rfl
    have h3 := axis_value (Y:=Y) (x:=vector w Y r) (d:=3) e3 rfl
    have h4 := axis_value (Y:=Y) (x:=vector w Y r) (d:=4) e4 rfl
    have h5 := axis_value (Y:=Y) (x:=vector w Y r) (d:=5) e5 rfl
    have hd (i : Label) : Value (vector w Y r) (Entry.integer 1) ⟪Y i,Y i⟫ :=
      Value.one.congr (by rw [real_inner_self_eq_norm_sq,s.s.minimal.1.2,one_pow])
    intro i j
    fin_cases i <;> fin_cases j
    · exact hd r.i
    · exact h0
    · exact h1
    · exact h2
    · exact h0.congr (real_inner_comm _ _)
    · exact hd r.j
    · exact h3
    · exact h4
    · exact h1.congr (real_inner_comm _ _)
    · exact h3.congr (real_inner_comm _ _)
    · exact hd r.k
    · exact h5
    · exact h2.congr (real_inner_comm _ _)
    · exact h4.congr (real_inner_comm _ _)
    · exact h5.congr (real_inner_comm _ _)
    · exact hd r.l

theorem Geom.side (h : Geom w q a Y r) : NN (vector w Y r) (QuadCharge.side (gram a)) :=
  (side_value h.rep).nn
    (sub_nonneg.mpr ((Minor.cofactor_bound h.setup.s h.setup.c.gaps h.first h.second
      (h.setup.f.opposite h.first h.second h.ne)).trans_eq (Minor.cof_eq _ _ _ _).symm))

end T22.Moment.MarkCharge
