import T22.RefOrbitSquares

/-! The three-variable and one-variable checks operate on the same
bills. A charge occurring on a triple is transferred exactly once to
its indicated edge, including the coefficient active on an insertion. -/
noncomputable section
namespace T22.WeakOrbit
open Labelled Labelled.Kronecker Entry MvPolynomial Finset
open Labelled.Seal (pairLayout)
open Labelled.Seal.Marked (segment product tag)
open CAP.Wsos (Params)
open Census Rank.Labels

abbrev Axis := Fin 3
def side (t : Tri) : Axis → Edge :=
  ![(t.1,t.2.1),(t.1,t.2.2),(t.2.1,t.2.2)]
def face (t : Tri) := Strong.face refCode t.1 t.2.1 t.2.2
def shift (e : Edge) (h : G) := (action h e.1, action h e.2)
def fits (w : ℕ) (e f : Edge) (h : G) : Prop :=
  (shift e h = f ∨ shift e h = f.swap) ∧ tag w e.1 e.2 = tag w f.1 f.2
instance (w : ℕ) (e f : Edge) (h : G) : Decidable (fits w e f h) := by unfold fits; infer_instance

structure Route where
  src : Tri
  g : G
  map : Axis → Axis

def Route.correct (w : ℕ) (t : Tri) (r : Route) : Prop :=
  ∀ i, fits w (side r.src i) (side t (r.map i)) r.g
instance (w : ℕ) (t : Tri) (r : Route) : Decidable (Route.correct w t r) :=
  by unfold Route.correct; infer_instance

structure Bill where
  key : Edge
  g : G
  flat : ℕ
  cut : ℕ

abbrev Gen := ℕ × Squares

structure Local where
  point : Tri
  routes : List Route
  bill : Axis → Bill
  coef : Axis → ℤ
  base : List Gen
  part : Option Axis → List Gen
  due : ℤ

structure Group where
  key : Edge
  inputs : List (Edge × G)
  base : List (List ℕ)
  part : List (List ℕ)
  due : ℤ

def Local.charges (r : Local) : List Bill := [r.bill 0,r.bill 1,r.bill 2]

def Bill.get (r : Bill) (d : ℕ) (x : Entry) (cut : Bool) :=
  (univariate r.flat (d+d+1) x).plus
    (if cut then univariate r.cut 5 x else integer 0)

def trio : (Axis → Entry) → Entry := fun a => ((a 0).plus (a 1)).plus (a 2)

namespace Local
def a (g : Chart) (r : Local) (i : Axis) :=
  product g.layout.p g.word (side r.point i).1 (side r.point i).2 i

def root (g : Chart) (r : Local) (u : Route) :=
  let p := g.layout.p
  g.mixed u.src.1 u.src.2.1 u.src.2.2 (a g r (u.map 0)) (a g r (u.map 1))
    (a g r (u.map 2)) (variableAt p (u.map 0)) (variableAt p (u.map 1))

def tilt (z : Entry) := ((rat 1000000 332511).times z).minus (rat 667489 332511)

def weight (g : Chart) (r : Local) (p : Option Axis) (n : ℕ) : Entry :=
  let v := a g r
  let i := Fin.ofNat 3 (n/2)
  let x := variableAt g.layout.p i
  if n < 6 then
    (if n%2 = 0 then (integer 1).plus x else (integer 1).minus x)
  else if n = 6 then det (v 0) (v 1) (v 2)
  else if n = 7 then det (tilt (v 0)) (tilt (v 1)) (tilt (v 2))
  else if n < 10 then integer 1
  else
    let lo := if p = none then 475000 else if p = some i then 334978 else 515000
    let hi := if p = some i then 475000 else 795000
    (integer 4).times (if n%2 = 0 then (v i).minus (rat lo 1000000)
      else (rat hi 1000000).minus (v i))

def sumSquares (g : Chart) (r : Local) (p : Option Axis) (l : List Gen) :=
  collect l fun b => (r.weight g p b.1).times (b.2.read g.layout)

def slope (x y z : Entry) :=
  let d := (((integer 1).plus x).minus y).minus z
  (d.minus ((rat 3 4).times (d.power 2))).plus ((rat 3 5).times ((y.minus z).power 2))

def faceCost (g : Chart) (r : Local) (p : Option Axis) : Entry :=
  match p with
  | none => integer 0
  | some i =>
    let v := a g r
    (scaled (r.coef i)).times (slope (v i) (v (i+1)) (v (i+2)))

def amount (g : Chart) (r : Local) (p : Option Axis) : Entry :=
  let cost := (integer 2).times (collect r.routes (r.root g))
  let earned := trio fun i =>
    (r.bill i).get g.degree (variableAt g.layout.p i) (decide (p = some i))
  (((earned.minus cost).minus (r.sumSquares g p r.base)).minus
    (r.sumSquares g p (r.part p))).minus (r.faceCost g p)

def check (g : Chart) (r : Local) (p : Option Axis) : Bool :=
  price g.layout.p g.layout.p.slots (r.amount g p) r.due

end Local

def filter (l : List Bill) (e : Edge) := l.filter (fun b => decide (b.key = e))

namespace Group

def weak (k : Fin 4) (r : Group) :=
  edge refCode r.key.1 r.key.2 && decide (k ≤ Price.Stages.orbit r.key.1 r.key.2)
def normPair (g : Chart) (r : Group) :=
  product pairLayout g.word r.key.1 r.key.2 0

def fullCost (g : Chart) (r : Group) :=
  let x := variableAt pairLayout 0
  collect r.inputs fun e => g.kAt e.1.1 e.1.2 (r.normPair g) x

def chord (g : Chart) (r : Group) :=
  (rat (Int.ofNat r.inputs.length) 2).times
    (Labelled.Seal.Marked.Minor.quoteAt pairLayout (tag g.word r.key.1 r.key.2))

def bound (l : List (List ℕ)) (i : ℕ) := l.getD i []

def twoSides (u : Entry) (n : ℕ) (l : List (List ℕ)) :=
  (((integer 1).minus u).times (squareOne (bound l 0) n u)).plus
    (((integer 1).plus u).times (squareOne (bound l 1) n u))

def restricted (u : Entry) (l : List (List ℕ)) :=
  (twoSides u 2 l).plus (squareOne (bound l 2) 3 u)

def weakAxis (z : Entry) :=
  ((rat 1000000 70011).times z).minus (rat 404989 70011)

def charge (k : Fin 4) (bonus : ℤ) (r : Group) :=
  if r.key = marked k then (integer r.inputs.length).times (scaled bonus) else integer 0

def amount (g : Chart) (k : Fin 4) (bonus : ℤ) (l : List Bill) (r : Group) (cut : Bool) :=
  let x := variableAt pairLayout 0
  let u := weakAxis (r.normPair g)
  let bill := collect (filter l r.key) (fun b => b.get g.degree x cut)
  let extra := if cut then (restricted u r.part).plus (r.charge k bonus) else integer 0
  ((((r.chord g).minus (r.fullCost g)).minus bill).minus
    (twoSides x 10 r.base)).minus extra

def check (g : Chart) (k : Fin 4) (bonus : ℤ) (l : List Bill) (r : Group) (cut : Bool) :=
  price pairLayout 20 (r.amount g k bonus l cut) r.due

end Group

end T22.WeakOrbit
