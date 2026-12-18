import T22.PriceChartRapid

noncomputable section
namespace T22.Price.Chart.Batch.Rapid
open CAP
open Tri (Index Input Vec Weight)
open T22.Price.Chart.Affine (packed count)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def dotN (v : Vec) (f : Index → ℕ) :=
  let plus := addN (fun i => Nat.mul (v i).toNat (f i))
  let minus := addN (fun i => Nat.mul (Int.neg (v i)).toNat (f i))
  Int.sub (.ofNat plus) (.ofNat minus)

def direct (n : ℕ) (b : ℕ) (c : Index → ℕ) (v : Vec) :=
  Int.sub (dotN v c) (Int.mul (addZ v) (.ofNat (Nat.mul b (ones 64 n))))

def lead (w : Bool) (d : Vec) :=
  direct (count w) 268435456 (fun r => packed w r (start d r)) d

def direction (w : Bool) (a : Axis) (d : Vec) :=
  direct (count w) 2097152 (fun r => packed w r (axis a)) d

def scalarN (z : Vec) :=
  shifted 156 (direct 156 268435456 (fun r => Edge.word r) z)

def lifted (w : Bool) (a : Axis) (v : ℕ) (u : Input) :=
  Lanes.reduce (fun i => Nat.mul (slot 64 v (ix w a u i)) (laneMask w a i)) (width w a)

def liftN (w : Bool) (a : Axis) (v : ℕ) (u : Input) :=
  Int.sub (.ofNat (lifted w a v u)) (repeatZ (count w) (2^62))

def sixN (n : ℕ) (p : Input → ℕ) :=
  lesser n (lesser n (lesser n (p 0) (p 1)) (lesser n (p 2) (p 3))) (lesser n (p 4) (p 5))

def minimum (n : ℕ) (u : Input → ℤ) :=
  Int.sub (.ofNat (sixN n (fun i => shifted n (u i)))) (repeatZ n (2^62))

def priceN (w : Bool) (a : Axis) (z d : Vec) :=
  frcN (scalarN z) fun v =>
  let m := direction w a d
  minimum (count w) fun u => liftN w a v u + (u.val:ℤ)*m

def amount (w : Bool) (g : Weight) :=
  (repeatZ (count w) (2^63+fixed g) + lead w g.d +
    priceN w 0 g.a g.d + priceN w 1 g.b g.d + priceN w 2 g.c g.d).toNat

def fast (w : Bool) (g : Weight) := small g && allHigh w (amount w g)

end T22.Price.Chart.Batch.Rapid
