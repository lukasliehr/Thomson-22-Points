import T22.RefStrongRoot
import T22.MomentRouting

/-! Exact affine lifts on all 34 normalized product intervals of
the marked tests. The cut index is read from the original route. -/
noncomputable section
namespace T22.Labelled.Seal
open T22.Labelled.Kronecker Entry MvPolynomial
open CAP.Wsos (Params)

structure Marked extends Case where
  word : ℕ

namespace Marked

def layout8 : Params := ⟨960,37,45,361,8,4,0,0,0,0,0,48,0,0,0⟩
def layout10 : Params := ⟨1152,56,66,661,10,5,0,0,0,0,0,48,0,0,0⟩

def layout (g : Marked) : Params := if g.degree ≤ 4 then layout8 else layout10

theorem sound (g : Marked) : Sound g.layout := by
  unfold layout
  split
  · exact ⟨CAP.Wsos.layoutInj_8, by decide, by decide, by decide, by decide⟩
  · exact ⟨CAP.Wsos.layoutInj_10, by decide, by decide, by decide, by decide⟩

def segment (w : ℕ) (i j : Label) : Span :=
  let b := Moment.Interval.span w i j
  ⟨b.lo,b.hi,b.nonempty⟩

theorem segment_swap (w : ℕ) (i j : Label) :
    segment w i j = segment w j i := by
  simp only [segment,Moment.Interval.span,Moment.Interval.read_rev w i j]

theorem coord_eq (w : ℕ) (i j : Label) (t : ℝ) :
    (segment w i j).coord t = (Moment.Interval.span w i j).norm t := by
  unfold segment Span.coord Moment.Box.norm
  simp only
  rw [sub_right_comm]

def tag (w : ℕ) (i j : Label) : ℕ :=
  CAP.slot 6 (CAP.slot 40 w (min i.val j.val + max i.val j.val * 22)) 0

def axis : ℕ → ℤ × ℤ × ℕ
  | 0 => (-177,223,400)
  | 1 => (-42572434879,151322434879,250000000000)
  | 2 => (-278483909879,393483909879,1000000000000)
  | 3 => (-118483909879,553483909879,1000000000000)
  | 4 => (-91,787,1600)
  | 5 => (-59,819,1600)
  | 6 => (-1499,18899,40000)
  | 7 => (-127,2911,6400)
  | 8 => (-75271,1815271,4000000)
  | 9 => (-2351,71951,160000)
  | 10 => (-929,109679,250000)
  | 11 => (311,4039,10000)
  | 12 => (511,4239,10000)
  | 13 => (233689,1666311,4000000)
  | 14 => (-54978099879,481290599879,897500000000)
  | 15 => (-319,13961,28720)
  | 16 => (-59,68269,143600)
  | 17 => (1049,53519,114880)
  | 18 => (139029,6681971,14360000)
  | 19 => (6829,266011,574400)
  | 20 => (31817,820808,1795000)
  | 21 => (4741,63469,143600)
  | 22 => (404989,70011,1000000)
  | 23 => (564989,230011,1000000)
  | 24 => (41,3,80)
  | 25 => (1027,77,2000)
  | 26 => (207,17,400)
  | 27 => (528,53,1000)
  | 28 => (127,32,200)
  | 29 => (131,28,200)
  | 30 => (269,49,400)
  | 31 => (1347,243,2000)
  | 32 => (271,47,400)
  | 33 => (688,107,1000)
  | _ => (-177,223,400)

def fits (a : ℤ × ℤ × ℕ) (e : Moment.Interval.Entry) :=
  0 < a.2.2 ∧ (a.1:ℝ)/a.2.2 = (e.box.lo+e.box.hi)/2 ∧
    (a.2.1:ℝ)/a.2.2 = (e.box.hi-e.box.lo)/2

set_option maxHeartbeats 6000000 in
open Moment.Interval in
theorem valid_axis : ∀ b, fits (axis b) (Moment.Interval.entry b)
  | 0 => (show fits (-177,223,400) entry0 from by
    norm_num [fits,Moment.Interval.Entry.box,entry0,Band.lo,Band.hi,Price.pathMin])
  | 1 => (show fits (-42572434879,151322434879,250000000000) entry1 from by
    norm_num [fits,Moment.Interval.Entry.box,entry1,Band.lo,Band.hi,Price.pathMin])
  | 2 => (show fits (-278483909879,393483909879,1000000000000) entry2 from by
    norm_num [fits,Moment.Interval.Entry.box,entry2,Band.lo,Band.hi,Price.pathMin])
  | 3 => (show fits (-118483909879,553483909879,1000000000000) entry3 from by
    norm_num [fits,Moment.Interval.Entry.box,entry3,Band.lo,Band.hi,Price.pathMin])
  | 4 => (show fits (-91,787,1600) entry4 from by
    norm_num [fits,Moment.Interval.Entry.box,entry4,Band.lo,Band.hi,Price.pathMin])
  | 5 => (show fits (-59,819,1600) entry5 from by
    norm_num [fits,Moment.Interval.Entry.box,entry5,Band.lo,Band.hi,Price.pathMin])
  | 6 => (show fits (-1499,18899,40000) entry6 from by
    norm_num [fits,Moment.Interval.Entry.box,entry6,Band.lo,Band.hi,Price.pathMin])
  | 7 => (show fits (-127,2911,6400) entry7 from by
    norm_num [fits,Moment.Interval.Entry.box,entry7,Band.lo,Band.hi,Price.pathMin])
  | 8 => (show fits (-75271,1815271,4000000) entry8 from by
    norm_num [fits,Moment.Interval.Entry.box,entry8,Band.lo,Band.hi,Price.pathMin])
  | 9 => (show fits (-2351,71951,160000) entry9 from by
    norm_num [fits,Moment.Interval.Entry.box,entry9,Band.lo,Band.hi,Price.pathMin])
  | 10 => (show fits (-929,109679,250000) entry10 from by
    norm_num [fits,Moment.Interval.Entry.box,entry10,Band.lo,Band.hi,Price.pathMin])
  | 11 => (show fits (311,4039,10000) entry11 from by
    norm_num [fits,Moment.Interval.Entry.box,entry11,Band.lo,Band.hi,Price.pathMin])
  | 12 => (show fits (511,4239,10000) entry12 from by
    norm_num [fits,Moment.Interval.Entry.box,entry12,Band.lo,Band.hi,Price.pathMin])
  | 13 => (show fits (233689,1666311,4000000) entry13 from by
    norm_num [fits,Moment.Interval.Entry.box,entry13,Band.lo,Band.hi,Price.pathMin])
  | 14 => (show fits (-54978099879,481290599879,897500000000) entry14 from by
    norm_num [fits,Moment.Interval.Entry.box,entry14,Band.lo,Band.hi,Price.pathMin])
  | 15 => (show fits (-319,13961,28720) entry15 from by
    norm_num [fits,Moment.Interval.Entry.box,entry15,Band.lo,Band.hi,Price.pathMin])
  | 16 => (show fits (-59,68269,143600) entry16 from by
    norm_num [fits,Moment.Interval.Entry.box,entry16,Band.lo,Band.hi,Price.pathMin])
  | 17 => (show fits (1049,53519,114880) entry17 from by
    norm_num [fits,Moment.Interval.Entry.box,entry17,Band.lo,Band.hi,Price.pathMin])
  | 18 => (show fits (139029,6681971,14360000) entry18 from by
    norm_num [fits,Moment.Interval.Entry.box,entry18,Band.lo,Band.hi,Price.pathMin])
  | 19 => (show fits (6829,266011,574400) entry19 from by
    norm_num [fits,Moment.Interval.Entry.box,entry19,Band.lo,Band.hi,Price.pathMin])
  | 20 => (show fits (31817,820808,1795000) entry20 from by
    norm_num [fits,Moment.Interval.Entry.box,entry20,Band.lo,Band.hi,Price.pathMin])
  | 21 => (show fits (4741,63469,143600) entry21 from by
    norm_num [fits,Moment.Interval.Entry.box,entry21,Band.lo,Band.hi,Price.pathMin])
  | 22 => (show fits (404989,70011,1000000) entry22 from by
    norm_num [fits,Moment.Interval.Entry.box,entry22,Band.lo,Band.hi,Price.pathMin])
  | 23 => (show fits (564989,230011,1000000) entry23 from by
    norm_num [fits,Moment.Interval.Entry.box,entry23,Band.lo,Band.hi,Price.pathMin])
  | 24 => (show fits (41,3,80) entry24 from by
    norm_num [fits,Moment.Interval.Entry.box,entry24,Band.lo,Band.hi,Price.pathMin])
  | 25 => (show fits (1027,77,2000) entry25 from by
    norm_num [fits,Moment.Interval.Entry.box,entry25,Band.lo,Band.hi,Price.pathMin])
  | 26 => (show fits (207,17,400) entry26 from by
    norm_num [fits,Moment.Interval.Entry.box,entry26,Band.lo,Band.hi,Price.pathMin])
  | 27 => (show fits (528,53,1000) entry27 from by
    norm_num [fits,Moment.Interval.Entry.box,entry27,Band.lo,Band.hi,Price.pathMin])
  | 28 => (show fits (127,32,200) entry28 from by
    norm_num [fits,Moment.Interval.Entry.box,entry28,Band.lo,Band.hi,Price.pathMin])
  | 29 => (show fits (131,28,200) entry29 from by
    norm_num [fits,Moment.Interval.Entry.box,entry29,Band.lo,Band.hi,Price.pathMin])
  | 30 => (show fits (269,49,400) entry30 from by
    norm_num [fits,Moment.Interval.Entry.box,entry30,Band.lo,Band.hi,Price.pathMin])
  | 31 => (show fits (1347,243,2000) entry31 from by
    norm_num [fits,Moment.Interval.Entry.box,entry31,Band.lo,Band.hi,Price.pathMin])
  | 32 => (show fits (271,47,400) entry32 from by
    norm_num [fits,Moment.Interval.Entry.box,entry32,Band.lo,Band.hi,Price.pathMin])
  | 33 => (show fits (688,107,1000) entry33 from by
    norm_num [fits,Moment.Interval.Entry.box,entry33,Band.lo,Band.hi,Price.pathMin])
  | _+34 => (show fits (-177,223,400) entry0 from by
    norm_num [fits,Moment.Interval.Entry.box,entry0,Band.lo,Band.hi,Price.pathMin])

def product (P : Params) (w : ℕ) (i j : Label) (x : Fin 3) : Entry :=
  let d := axis (tag w i j)
  (rat d.1 d.2.2).plus ((rat d.2.1 d.2.2).times (variableAt P x))

theorem product_eq (P : Params) (w : ℕ) (i j : Label) (x : Fin 3) :
    Models P (product P w i j x) ((segment w i j).affine x) :=
  let ⟨hd,ha,hb⟩ := valid_axis (tag w i j)
  ((Models.rat _ _ hd).plus ((Models.rat _ _ hd).times (Models.variableAt x))).congr
    (by rw [ha,hb]; rfl)

def point (w : ℕ) (i j : Label) := product pairLayout w i j 0
theorem point_eq (w : ℕ) (i j : Label) :
    Models pairLayout (point w i j) ((segment w i j).affine 0) := product_eq _ _ _ _ _

end Marked
end T22.Labelled.Seal
