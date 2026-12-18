import T22.RankRange

/-! Four domains of the second rank test. All abscissas are integer
multiples of 1/1024, with the same 2^38 price scale as in the first pass. -/
noncomputable section
namespace T22.Rank.Direct.Second
open Scalar Curve

inductive Mode where
  | joint | full | strong | weak
  deriving DecidableEq

def allowed (m : Mode) (v : Kind) : Prop :=
  match m with
  | .joint | .full => True
  | .strong => v.e = 1
  | .weak => v.e = 1 ∧ 0 < v.i

def strongDomain : Grid := ⟨475000,320000,1000000⟩
def weakDomain : Grid := ⟨334978,140022,1000000⟩

def fullDomain (v : Kind) : Grid :=
  if v.e = 0 then
    let d := Kind.rise v.c
    let l := (2*475000^2:ℤ)*v.c - 1000*d
    let u : ℤ := if v.c = 0 then 115 else if v.c = 1 then 435 else 470
    ⟨l, u*d-l, 1000*d⟩
  else strongDomain

def domain (m : Mode) (v : Kind) : Grid :=
  match m with
  | .joint => v.interval
  | .full => fullDomain v
  | .strong => strongDomain
  | .weak => weakDomain

def test (m : Mode) (v : Kind) (bank : ℕ) := Curve.covers v 292 bank (domain m v)

end T22.Rank.Direct.Second
