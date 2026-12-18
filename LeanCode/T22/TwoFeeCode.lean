import T22.TwoFeeRest
import T22.TwoBorder

/-! The two sparse marker vectors are computed using the exact
integer square root, then rounded separately for each mode. -/
noncomputable section
namespace T22.Two.FeeFit
open T22.ForceCross (R cheb)
open T22.ForceCross.Code (sigma)
open ForcePlain

def diagR (w : Witness) (m : Mode) (q : ℕ) :=
  let b := block w m
  seek w b m q fun i => matrixR b i i * sideR w m

def partR (w : Witness) (m : Mode) (t : R) :=
  (R.nat 1 - t^2)^m.val * (borderR w m 0 t - (diagR w m 0 + diagR w m 1))

def totalR (w : Witness) (t : R) := R.divide (sigma 16 (fun m => partR w m t)) 10

def coordR (u : R) := R.divide (R.nat 475 + R.nat 40*u) 1000

def remR (r : Remainder) (u : R) :=
  R.divide (R.int r.base + R.sum (fun i => R.int (r.rest.getD i 0) * cheb u (i+1))
    r.rest.length) r.den

def zero (w : Witness) : Bool :=
  let u := R.onevar 0
  zeroR (totalR w (coordR u) - polyR (feePoly w) u - remR (rest w) u)

open Finset
def cost (r : Remainder) : ℕ :=
  ∑ i ∈ range r.rest.length, (r.rest.getD i 0).natAbs

def Valid (r : Remainder) : Prop :=
  0 < r.den ∧ (cost r:ℤ) ≤ r.base ∧
    10^8 * (r.base + (cost r:ℤ)) ≤ r.den

instance (r : Remainder) : Decidable (Valid r) := by unfold Valid; infer_instance

end T22.Two.FeeFit
