import T22.PriceChartReduced

/-! Compute the univariate part once at each side of a triangle and
reuse it for all four markings on that triangle. -/
noncomputable section
namespace T22.Price.Chart.Batch.Reuse
open CAP Rank.Labels Strong
open Tri (Weight Vec)
open T22.Price.Chart.Affine (count)
set_option maxRecDepth 10000

def line (w : Bool) (a : Axis) (v : ℕ) (d : Vec) :=
  let m := Rapid.direction w a d
  Rapid.minimum (count w) fun u => Tile.lift w a v u + (u.val:ℤ)*m

def board (w : Bool) (g : Weight) (x y z : ℕ) :=
  (repeatZ (count w) (2^63+Rapid.fixed g) + Rapid.lead w g.d +
    line w 0 x g.d + line w 1 y g.d + line w 2 z g.d).toNat

def test (w : Bool) (g : Weight) (x y z : ℕ) :=
  Rapid.small g && frcN (board w g x y z) fun u => Sparse.scan w g u 10 0 (count w)

def faceOK (q : ℕ) (d : Detail) (i j k : Vertex) :=
  let C := Fast.weight d i j k false
  let a := Nat.beq (Speed.degree q i) 4
  let b := Nat.beq (Speed.degree q j) 4
  let c := Nat.beq (Speed.degree q k) 4
  frcN (Rapid.scalarN C.a) fun x =>
    frcN (Rapid.scalarN C.b) fun y =>
      frcN (Rapid.scalarN C.c) fun z =>
        test false C x y z &&
        (b || c || test true (Fast.weight d i j k true) x y z) &&
        (a || c || test true (Fast.weight d j i k true) y x z) &&
        (a || b || test true (Fast.weight d k i j true) z x y)

def here (q : ℕ) (d : Detail) (i j k : Vertex) :=
  !Nat.blt j.val k.val || faceOK q d i j k

def rig (q : ℕ) (d : Detail) (i j : Vertex) :=
  if Nat.blt i.val j.val && edge q i j then
    Nat.beq (Fast.hits q i j) 2 && here q d i j (d.input.atFst i j) &&
      here q d i j (d.input.atSnd i j)
  else true

end T22.Price.Chart.Batch.Reuse
