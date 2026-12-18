import T22.LocalRimCode

/-! Contributions local to a split face. The sorted edge order is
(ij, ik, jk). Every coefficient comes with its sign or Gram witness. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open CAP.Wsos (Params)
open T22.Labelled.Kronecker
open Moment.Theta

structure Quad where
  a : ℕ
  b : ℤ
  c : ℕ

structure Border where
  delaunay : ℕ
  slope : ℕ
  inner : Quad
  slack : ℕ
  quartic : ℕ
  lowA : Quad
  highA : Quad
  lowB : Quad
  highB : Quad

structure Extra where
  transfer : Transfer
  offset : Label → Label → ℕ
  star : Label → Bool → ℕ
  rim : Label → Label → Border
  rev : Label → Label → Label → ℕ
  localSq : Label → Label → Label → Option (Fin 3) → ℕ

inductive Spot where
  | full | weak | left | right
deriving DecidableEq

def spot (a b : Fin 3) : Option (Fin 3) → Spot
  | none => .full
  | some p => if p=a then .weak else if p=b then .left else .right

namespace Code

def weight (v : ℕ) := rat v (2^88)
def pos (B : Quad) (x : Code) : Code :=
  if B.b.natAbs^2 ≤ B.a * B.c then
    weight B.a + (rat (2*B.b) (2^88) + weight B.c*x)*x
  else 0

def raw (c : List Moment.Theta.Term) (x y z : Code) : Code :=
  match c with
  | [] => 0
  | a::t => rat a.num (2^30)*x.cheb a.i*y.cheb a.j*z.cheb a.k + raw t x y z

def strong (x : Code) := (rat 200 1*x - rat 127 1)*rat 1 32
def inserted (x : Code) := (rat 1000000 1*x - rat 404989 1)*rat 1 70011
def adjacent (x : Code) := (rat 200 1*x - rat 131 1)*rat 1 28

def contact (p : Bool) (x y z : Code) :=
  raw (if p then table1 else table0) (strong x) (strong y) (strong z)
def opposite (p : Bool) (x y z : Code) :=
  raw (if p then table3 else table2) (inserted x) (adjacent y) (adjacent z)
def incident (p : Bool) (x y z : Code) :=
  raw (if p then table5 else table4) (inserted x) (adjacent y) (adjacent z)

def average (m : ℕ) (a b : Code) : Code :=
  if m=0 then a else if 4 ≤ m then b else rat (↑(4-m:ℕ)) 4*a + rat m 4*b

def angle (p : Bool) (m : ℕ) (s : Spot) (x y z : Code) : Code :=
  match s with
  | .full => average m (contact p x y z) (contact p x z y)
  | .weak => average m (opposite p x y z) (opposite p x z y)
  | .left => incident p y x z
  | .right => incident p z x y

def angleCap (p : Bool) (d : ℕ) : Code :=
  rat (if p then 6283185307179588 else -6283185307179586) (10^15*d)

def quadLoss (a b : Quad) (x : Code) :=
  (1-strong x)*pos a (strong x) + (1+strong x)*pos b (strong x)

def onContact (B : Border) (loss : Bool) (x : Code) : Code :=
  let r := if loss then (1 : Code) else 0
  (rat 1 2*(x-rat 475 1000)-rat 40 1000*r)*quadLoss B.lowA B.highA x +
  (rat 1 2*(x-rat 404 1000)-rat 111 1000*r)*quadLoss B.lowB B.highB x

def weakP (x y z : Code) :=
  let d := 1+x-y-z
  d - rat 3 4*d^2 + rat 3 5*(y-z)^2

def weakR (x y z : Code) := 1+x-y-z + rat 66 100*(y-z)^4

def onWeak (B : Border) (m : ℕ) (x y z : Code) : Code :=
  let r := inserted x
  let price := weight B.slope + pos B.inner r + weight B.slack*(1-r^2)
  let geometry := angle true m .weak x y z + incident false x y z + incident false x z y
  weight B.delaunay * geometry - price*weakP x y z - weight B.quartic*weakR x y z

def faceSide (B : Border) (m D W : ℕ) (s : Spot) (x y z u : Code) : Code :=
  match s with
  | .full => 0 - onContact B false x
  | .weak => credit W u + onWeak B m x y z
  | _ => credit D u - onContact B true x

def mono : ℕ → Code
  | 0 => 1
  | 1 => axis 2
  | 2 => axis 1
  | 3 => axis 0
  | 4 => axis 2 ^ 2
  | 5 => axis 1 * axis 2
  | 6 => axis 1 ^ 2
  | 7 => axis 0 * axis 2
  | 8 => axis 0 * axis 1
  | _ => axis 0 ^ 2

def sq (h n start : ℕ) :=
  sum n fun i => (sum n fun j => rat (Factory.signed 48 h (start+i*n+j)) (2^40)*mono j)^2

def window (p : Option (Fin 3)) (j : Fin 3) : ℤ × ℤ :=
  match p with
  | none => (475000,795000)
  | some i => if i = j then (334978,475000) else (515000,795000)

def ends (h : ℕ) (p : Option (Fin 3)) (j : Fin 3) (x : Code) : Code :=
  let r := window p j
  let k := 100+32*j.val
  rat 4 1*(x-rat r.1 1000000)*sq h 4 k + rat 4 1*(rat r.2 1000000-x)*sq h 4 (k+16)

def move (x : Code) := rat 1000000 332511*x - rat 667489 332511

def plane (x y z : Code) :=
  let a := move x
  let b := move y
  let c := move z
  1+rat 2 1*a*b*c-a^2-b^2-c^2

def cost (h : ℕ) (p : Option (Fin 3)) (x y z : Code) :=
  if h = 0 then (0:Code)
  else sq h 10 0 + ends h p 0 x + ends h p 1 y + ends h p 2 z + sq h 1 196*plane x y z

end Code

namespace Extra

variable (E : Extra)

def order (q : ℕ) (i j k : Label) : Code :=
  Code.sum 22 fun n =>
    let l := Fin.ofNat 22 n
    if Strong.face q i j l then
      if l < k then (1:Code) else if k < l then 0-1 else 0
    else 0

def side (q : ℕ) (i j k : Label) (s : Spot) (x y z u : Code) : Code :=
  let m := E.rev i j k
  let a := fun p => Code.weight (E.star k p) *
    (Code.angle p m s x y z - Code.angleCap p (Rank.degree q k))
  a false + a true +
    Code.faceSide (E.rim i j) m (E.transfer.lost i j) (E.transfer.inserted i j) s x y z u -
    (if s = .weak then order q i j k * Code.credit (E.offset i j) u else 0)

def expr (q w : ℕ) (i j k : Label) (p : Option (Fin 3)) : Code :=
  let x := Code.point w i j 0
  let y := Code.point w i k 1
  let z := Code.point w j k 2
  E.side q i j k (spot 0 1 p) x y z (Code.axis 0) +
    E.side q i k j (spot 1 0 p) y x z (Code.axis 1) +
    E.side q j k i (spot 2 0 p) z x y (Code.axis 2) -
    Code.cost (E.localSq i j k p) p x y z

def pack (P : Params) (q w : ℕ) (i j k : Label) (p : Option (Fin 3)) : Entry :=
  (E.expr q w i j k p).pack P
def poly (q w : ℕ) (i j k : Label) (p : Option (Fin 3)) : Poly :=
  (E.expr q w i j k p).poly

theorem models (P : Params) (q w : ℕ) (i j k : Label) (p : Option (Fin 3)) :
    Models P (E.pack P q w i j k p) (E.poly q w i j k p) :=
  (E.expr q w i j k p).models P

end Extra
end T22.Labelled.Seal.Marked
