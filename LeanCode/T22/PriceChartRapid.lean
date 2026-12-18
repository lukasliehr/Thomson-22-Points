import T22.PriceChartGate

/-! Inline all twelve weights and accumulate all error allowances
with natural arithmetic. This keeps Finset reduction out of the
per-face numerical comparison. -/
noncomputable section
namespace T22.Price.Chart.Batch.Rapid
open CAP
open Tri (Vec Index Input Weight)
open T22.Price.Chart.Affine (packed count)
set_option maxRecDepth 9000
set_option maxHeartbeats 1700000

def addN (f : Index → ℕ) := (Nat.add (Nat.add (Nat.add (f 0) (Nat.add (f 1) (f 2))) (Nat.add (f 3) (Nat.add (f 4) (f 5)))) (Nat.add (Nat.add (f 6) (Nat.add (f 7) (f 8))) (Nat.add (f 9) (Nat.add (f 10) (f 11)))))

def addZ (f : Index → ℤ) := (Int.add (Int.add (Int.add (f 0) (Int.add (f 1) (f 2))) (Int.add (f 3) (Int.add (f 4) (f 5)))) (Int.add (Int.add (f 6) (Int.add (f 7) (f 8))) (Int.add (f 9) (Int.add (f 10) (f 11)))))

def norm (v : Vec) := addN (fun i => (v i).natAbs)

def joint (v : Vec) := addN (fun i =>
  Nat.mul (v i).natAbs (if Nat.blt i.val 3 then 1100 else 810))

def fee (g : Weight) :=
  Nat.add (Nat.shiftLeft (Nat.add (Nat.add (norm g.a) (norm g.b)) (norm g.c)) 2) (joint g.d)

def fixed (g : Weight) := Int.sub g.fixed (Int.ofNat (fee g))

def small (g : Weight) :=
  Nat.ble (norm g.a) 4294967296 && Nat.ble (norm g.b) 4294967296 &&
  Nat.ble (norm g.c) 4294967296 && Nat.ble (norm g.d) 6442450944 &&
  Nat.ble (fixed g).natAbs 2305843009213693952

def weighted (n : ℕ) (b : ℕ) (c : Index → ℕ) (v : Vec) :=
  let off := Int.ofNat (Nat.mul b (ones 64 n))
  addZ (fun i => Int.mul (v i) (Int.sub (Int.ofNat (c i)) off))

def basic (w : Bool) (d : Vec) :=
  weighted (count w) 268435456 (fun r => packed w r (start d r)) d

def slope (w : Bool) (a : Axis) (d : Vec) :=
  weighted (count w) 2097152 (fun r => packed w r (axis a)) d

def scalar (z : Vec) :=
  shifted 156 (weighted 156 268435456 (fun r => Edge.word r) z)

def prices (w : Bool) (a : Axis) (z d : Vec) :=
  frcN (scalar z) fun v =>
  let m := slope w a d
  six (count w) fun u => repeatAxis w a (fun i => take v (ix w a u i)) + (u.val:ℤ)*m

def tally (w : Bool) (g : Weight) :=
  (repeatZ (count w) (2^63+fixed g) + basic w g.d +
    prices w 0 g.a g.d + prices w 1 g.b g.d + prices w 2 g.c g.d).toNat

def easy (w : Bool) (g : Weight) := small g && allHigh w (tally w g)

end T22.Price.Chart.Batch.Rapid
