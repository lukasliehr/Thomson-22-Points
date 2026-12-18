import T22.FaceMarkedGram

/-! A repeated root has only a zeroth angular contribution at its
own label. The opposite endpoint uses the ordinary diagonal norm. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

namespace Swift
open Piece
variable (g : Marked)

def charge (i j : Label) (x : Entry) :=
  if g.nullIndex i j then integer 0
  else if g.orders = 0 then left g i j x
  else ((integer 2).times (g.bilinear i i j 0 (integer 0) X₀)).plus (square g i j x)

theorem edge_eq (ok : validStore g.rows = true) (hb : g.empty = true)
    {i j : Label} (h : i ≠ j) {u : Entry} {U : Poly}
    (hu : Models pairLayout u U) (hx : g.Good pairLayout i j X₀ U) :
    Models pairLayout (charge g i j u) (line g i j U) := by
  unfold charge
  split
  · rename_i hv
    simpa only [left,hv,if_true] using left_eq g ok hb hu hx
  split
  · exact left_eq g ok hb hu hx
  · rename_i nz
    have ho := Nat.pos_of_ne_zero nz
    have hv := g.bilinear_eq ok 0 (g.at_root i) hx
    rw [line,first_only _ _ _ _ ho,second_only _ _ _ _ ho,← two_mul]
    exact (Models.two.times hv).plus (square_eq g ok h hu hx)

def compact (i j : Label) : Entry :=
  let t := point g.word i j
  ((split g i j).plus ((charge g i j t).plus (charge g j i t))).plus
    ((integer 2).times (g.zonal i j t))

theorem compact_eq (ok : validStore g.rows = true) (hb : g.empty = true)
    {i j : Label} (h : i < j) :
    Models pairLayout (compact g i j)
      (g.forms.pairPoly Zero i j ((segment g.word i j).affine 0)) :=
  have t := point_eq g.word i j
  have x := g.at_axis pairLayout h.ne 0
  (((split_eq g h.ne).plus ((edge_eq g ok hb h.ne t x).plus
     (edge_eq g ok hb h.ne.symm t (g.swap x)))).plus
    (Models.two.times (g.zonal_eq ok i j t))).congr (by
      rw [Data.pairPoly,show plug (Zero i j) _ = 0 by simp [Zero,plug],sub_zero]
      simp only [line,add_assoc]
      rfl)

end Swift
end T22.Labelled.Seal.Marked
