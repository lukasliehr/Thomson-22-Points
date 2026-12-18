import T22.MomentStars

/-! All hinge weights are proved on the same tuple of four labels.
Restricting to additional events, averaging, and multiplying by
nonnegative endpoint supports all preserve these signs. -/
noncomputable section
namespace T22.Moment.Marked
open Endgame Census Strong Price Rank.Labels Finset
open scoped RealInnerProductSpace Classical

structure Hinge (q : ℕ) where
  i : Vertex
  j : Vertex
  k : Vertex
  l : Vertex
  ne : k ≠ l
  f : face q i j k = true
  g : face q i j l = true

inductive SideRule where
  | minor
  | plane (v : Fin 4)
  | opposite
  | rim
  | quadratic
  | quartic

def hinge (t : SideRule) (x a b c d y : ℝ) (A B C D : V) :=
  match t with
  | .minor => Minor.cof A B C D - 0.047
  | .plane v => if x < 0.475 then Rim.signed A B C D v else 0
  | .opposite => if x < 0.475 then 9/32+15/32*x-y else 0
  | .rim => if x < 0.475 then 513/256+2*x-(a+b+c+d) else 0
  | .quadratic => if x < 0.475 then Rim.P x a b + Rim.P x c d else 0
  | .quartic => if x < 0.475 then Rim.R x a b + Rim.R x c d else 0

def Hinge.eval {q : ℕ} (h : Hinge q) (t : SideRule) (Y : Config) :=
  let A := Y h.i
  let B := Y h.j
  let C := Y h.k
  let D := Y h.l
  hinge t ⟪A,B⟫ ⟪A,C⟫ ⟪B,C⟫ ⟪A,D⟫ ⟪B,D⟫ ⟪C,D⟫ A B C D

variable {Y : Config} {q w : ℕ}

theorem Hinge.nonneg (s : Setup Y q w) (h : Hinge q) (t : SideRule) :
    0 ≤ h.eval t Y :=
  have base : 0 ≤ Minor.cof (Y h.i) (Y h.j) (Y h.k) (Y h.l)-0.047 :=
    sub_nonneg.mpr ((Minor.cofactor_bound s.s s.c.gaps h.f h.g
      (s.f.opposite h.f h.g h.ne)).trans_eq (Minor.cof_eq _ _ _ _).symm)
  if e : ⟪Y h.i,Y h.j⟫ < 0.475 then
    have both := Rim.paired s.s s.c.gaps s.f h.f h.g h.ne e
    match t with
    | .minor => base
    | .plane v => (Rim.row_sign s.s s.c.gaps s.f h.f h.g h.ne e v).trans_eq (if_pos e).symm
    | .opposite => (sub_nonneg.mpr (Rim.opposite s.s s.c.gaps s.f h.f h.g h.ne e)).trans_eq
        (if_pos e).symm
    | .rim => (sub_nonneg.mpr both.rim).trans_eq (if_pos e).symm
    | .quadratic => both.degree2.trans_eq (if_pos e).symm
    | .quartic => both.degree4.trans_eq (if_pos e).symm
  else by cases t <;> simp [Hinge.eval,hinge,e,base]

end T22.Moment.Marked
