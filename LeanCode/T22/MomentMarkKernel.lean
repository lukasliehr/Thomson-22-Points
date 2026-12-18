import T22.MomentSixDet
import T22.MomentSixPanel
import T22.MomentMarkedAdjust
import T22.RefSixTri

/-! The marked four-label calculation. A single word specifies the six
product bands. A test can be unconditional, can split at the central
contact threshold, or can assume a particular insertion. -/
noncomputable section
namespace T22.Moment.MarkCharge
open T22.Six T22.Moment.QuadCharge
open Labelled.Seal (Marked)

inductive Kind
  | plain
  | split
  | inserted
  deriving DecidableEq,Inhabited

inductive Branch
  | full
  | contact
  | weak
  deriving DecidableEq,Inhabited

structure Part4 where
  kind : Kind
  tags : ℕ
  terms : Terms
  left : ℕ
  right : ℕ
  units : ℕ

structure Panel4 where
  frames : List Frame
  part : Part4

structure Certificate where
  bits : ℕ
  count : ℕ
  rank : ℤ
  free : ℕ
  ends : List ℕ
  sideMass : ℕ
  slopes : ℕ
  rim : ℕ
  opposite : ℕ
  compound : List ℕ
  positions : List ℕ

def axis (a : ℕ) (j : Fin 6) : Entry :=
  let t := Labelled.Seal.Marked.axis (CAP.slot 6 a j.val)
  (Entry.rat t.1 t.2.2).plus ((Entry.rat t.2.1 t.2.2).times (Entry.variableAt params j))

def gram (a : ℕ) : GMat :=
  let e := Entry.integer 1
  let f := axis a
  ![![e,f 0,f 1,f 2],![f 0,e,f 3,f 4],
    ![f 1,f 3,e,f 5],![f 2,f 4,f 5,e]]

def localAxis (a : ℕ) (b : Branch) (j : Fin 6) : Entry :=
  let t := axis a j
  match b with
  | .full => Entry.variableAt params j
  | .contact => if j = 0 then ((Entry.rat 200 32).times t).minus (Entry.rat 127 32)
      else Entry.variableAt params j
  | .weak => if j = 0 then ((Entry.rat 1000000 70011).times t).minus (Entry.rat 404989 70011)
      else if j = 5 then Entry.variableAt params j
      else ((Entry.rat 200 28).times t).minus (Entry.rat 131 28)

def near (a : ℕ) (b : Branch) (j : Fin 6) := (Entry.integer 1).minus ((localAxis a b j).power 2)
def tip (a : ℕ) (b : Branch) (i : Fin 12) :=
  let t := localAxis a b (Fin.ofNat 6 (i.val/2))
  if i.val % 2 = 0 then (Entry.integer 1).minus t else (Entry.integer 1).plus t

def column (u k : ℕ) := spread 1 48 (CAP.slot 336 u k)
def wide (u k : ℕ) := spread 2 48 (CAP.slot 1344 u k)

def circles (a : ℕ) (b : Branch) (p : Certificate) : Entry :=
  let f := square 2 48 0 28 (wide p.free)
  let ends := Entry.sumF (fun j : Fin 6 => (near a b j).times
    (square 1 48 0 7 (column (p.ends.getD j.val 0))))
  let cut := (Entry.integer p.sideMass).times (side (gram a))
  let c := cmpdTri (gram a) 48 0 (fun j => column (p.compound.getD j.val 0))
  let v := Entry.sumF (fun i : Fin 12 => (tip a b i).times
    (positionTri (gram a) 48 0 (fun j => column (p.positions.getD (4*i.val+j.val) 0))))
  ((f.plus ends).plus cut).plus (c.plus v)

def cofactor (g : GMat) (i j : Fin 4) : Entry :=
  (((Entry.integer 1).neg).power (i.val+j.val)).times
    (minor (fun r s => g (i.succAbove r) (j.succAbove s)))

def signedRow (g : GMat) (i : Fin 4) : Entry :=
  let u := Entry.sumF (cofactor g i)
  if i < 2 then u.neg else u

def planes (a : ℕ) (d : ℕ) : Entry :=
  Entry.sumF fun i : Fin 4 =>
    (signedRow (gram a) i).times (Entry.sumF fun j : Fin 12 =>
      (Entry.integer (CAP.slot 96 d (12*i.val+j.val))).times (tip a .weak j))

def rimWeight (g : GMat) :=
  ((Entry.rat 513 256).plus ((Entry.integer 2).times (g 0 1))).minus
    ((((g 0 2).plus (g 1 2)).plus (g 0 3)).plus (g 1 3))

def oppositeWeight (g : GMat) :=
  ((Entry.rat 9 32).plus ((Entry.rat 15 32).times (g 0 1))).minus (g 2 3)

def weakExtras (a : ℕ) (p : Certificate) :=
  let r := (rimWeight (gram a)).times (square 1 48 0 7 (column p.rim))
  let o := (oppositeWeight (gram a)).times (square 1 48 0 7 (column p.opposite))
  (planes a p.slopes).plus (r.plus o)

def innerCharge (a : ℕ) (b : Branch) (p : Certificate) :=
  if b = .weak then (circles a b p).plus (weakExtras a p) else circles a b p

def triCode (w : ℕ) (i j k : Fin 6) : Entry :=
  Entry.total (fun n =>
    (((Entry.rat (Labelled.Factory.signed 64 w n) (2^48)).times
        ((Entry.variableAt params i).power (exp n).1)).times
        ((Entry.variableAt params j).power (exp n).2.1)).times
        ((Entry.variableAt params k).power (exp n).2.2)) 35

def base (t : Terms) : Entry :=
  ((triCode t.a 0 1 3).plus (triCode t.b 0 2 4)).plus ((triCode t.c 1 2 5).plus (triCode t.d 3 4 5))

def termsAt (f : Part4) (b : Branch) :=
  if f.kind = .split ∧ b = .weak then
    (base f.terms).plus ((triCode f.left 0 1 3).plus (triCode f.right 0 2 4))
  else base f.terms

def charge (a : ℕ) (b : Branch) (p : Certificate) :=
  (Entry.rat 2 ((p.count+1)*4^p.bits)).times (innerCharge a b p)

def loss (f : Part4) (b : Branch) (p : Certificate) :=
  (((Entry.rat p.rank (2^52)).times (det (gram f.tags))).minus
    (charge f.tags b p)).minus (termsAt f b)

def approve (u : ℕ) (v : Entry) :=
  Digits.check params params.slots v &&
    decide (-(u:ℤ)*v.den ≤ 2^52 * Digits.score params.W params.slots v.num)

def Passed (f : Part4) (b : Branch) : Prop := ∃ p, approve f.units (loss f b p) = true

def Valid (f : Part4) : Prop :=
  match f.kind with
  | .plain => Passed f .full
  | .split => Passed f .contact ∧ Passed f .weak
  | .inserted => Passed f .weak

end T22.Moment.MarkCharge
