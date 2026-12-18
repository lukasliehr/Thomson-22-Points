import T22.MomentSixDet
import T22.MomentSixPanel

/-! The six axes of a four-label patch are the five contact products
and a product of the two opposite corners. They are normalized using
the same spans as in the triangle comparisons. -/
noncomputable section
namespace T22.Moment.QuadCharge
open T22.Six T22.Labelled.Seal
open scoped RealInnerProductSpace
abbrev row := Census.strong.row 2

def Frame.valid (r : Frame) : Bool :=
  Strong.face row r.i r.j r.k && Strong.face row r.i r.j r.l &&
    (r.k != r.l) && (tag row r.k r.l == 3)

def Frame.vars (Y : Config) (r : Frame) : Vector6 :=
  ![coord Y r.i r.j,coord Y r.i r.k,coord Y r.i r.l,coord Y r.j r.k,
    coord Y r.j r.l,coord Y r.k r.l]

def Frame.points (Y : Config) (r : Frame) : Quad := ![Y r.i,Y r.j,Y r.k,Y r.l]

def line (i : Fin 6) : Entry :=
  if i = 5 then (Entry.rat (-977) 71800).plus ((Entry.rat 34723 71800).times
    (Entry.variableAt params i))
  else (Entry.rat 127 200).plus ((Entry.rat 32 200).times (Entry.variableAt params i))

def matrix : GMat :=
  let e := Entry.integer 1
  ![![e,line 0,line 1,line 2],![line 0,e,line 3,line 4],
    ![line 1,line 3,e,line 5],![line 2,line 4,line 5,e]]

structure Assumptions (Y : Config) : Prop where
  state : Census.State Y row
  compat : Price.Compatible Y row
  full : Census.Full Y row
  nonedges : Packed.Bern.Nonedges Y row
  numbers : Drawing.Numerical Y

variable {Y : Config} {r : Frame} {i j : Vertex} {x : Vector6}

theorem contact (e : Rank.Labels.edge row i j = true) {a : Fin 6}
    (ha : a ≠ 5) (h : x a = coord Y i j) : Value x (line a) ⟪Y i,Y j⟫ := by
  rw [line,if_neg ha]
  apply ((Value.rat 127 200 (by decide)).plus
    ((Value.rat 32 200 (by decide)).times (Value.var a))).congr
  rw [h,coord,Labelled.Seal.segment,tag,Packed.Bern.tag,if_pos e]
  norm_num [seg,Reference.contactSeg,Labelled.Span.coord]
  ring

theorem opposite (e : tag row i j = 3) (h : x 5 = coord Y i j) :
    Value x (line 5) ⟪Y i,Y j⟫ := by
  rw [line,if_pos rfl]
  apply ((Value.rat (-977) 71800 (by decide)).plus
    ((Value.rat 34723 71800 (by decide)).times (Value.var 5))).congr
  rw [h,coord,Labelled.Seal.segment,e]
  norm_num [seg,Labelled.Span.coord]
  ring

structure Domain (x : Vector6) (A : Quad) : Prop where
  cube : Cube x
  rep : Represents x matrix A
  sign : NN x (side matrix)

theorem domain (hy : Assumptions Y) (hr : r.valid = true) :
    Domain (r.vars Y) (r.points Y) := by
  simp only [Frame.valid,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hr
  obtain ⟨⟨⟨hk,hl⟩,hkl⟩,h5⟩ := hr
  have hn := Minor.solid hy.state hy.full hy.numbers hk hl hkl
  simp only [Strong.face,Bool.and_eq_true] at hk hl
  obtain ⟨⟨ij,ik⟩,jk⟩ := hk
  obtain ⟨⟨_,il⟩,jl⟩ := hl
  have h0 := contact (Y:=Y) (x:=r.vars Y) ij (a:=0) (by decide) rfl
  have h1 := contact (Y:=Y) (x:=r.vars Y) ik (a:=1) (by decide) rfl
  have h2 := contact (Y:=Y) (x:=r.vars Y) il (a:=2) (by decide) rfl
  have h3 := contact (Y:=Y) (x:=r.vars Y) jk (a:=3) (by decide) rfl
  have h4 := contact (Y:=Y) (x:=r.vars Y) jl (a:=4) (by decide) rfl
  have h5' := opposite (Y:=Y) (x:=r.vars Y) h5 rfl
  have hd (i : Vertex) : Value (r.vars Y) (Entry.integer 1) ⟪Y i,Y i⟫ :=
    Value.one.congr (by rw [real_inner_self_eq_norm_sq,hy.state.minimal.1.2,one_pow])
  have rep : Represents (r.vars Y) matrix (r.points Y) := by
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
    · exact h5'
    · exact h2.congr (real_inner_comm _ _)
    · exact h4.congr (real_inner_comm _ _)
    · exact h5'.congr (real_inner_comm _ _)
    · exact hd r.l
  refine ⟨?_,rep,(side_value rep).nn hn⟩
  have hc {i j : Vertex} (ne : i ≠ j) : |coord Y i j| ≤ 1 :=
    Labelled.Span.cube _ (inBox hy.state hy.compat hy.full hy.nonedges i j ne)
  intro i
  fin_cases i
  · exact hc (Price.different ij)
  · exact hc (Price.different ik)
  · exact hc (Price.different il)
  · exact hc (Price.different jk)
  · exact hc (Price.different jl)
  · exact hc hkl

end T22.Moment.QuadCharge
