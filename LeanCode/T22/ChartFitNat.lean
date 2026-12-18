import Lean.Elab.Term
import CAPNumeral.Hex

/-! Expand two 32-bit coefficients to two 64-bit lanes. The expanded
numeral is transparent to the kernel. -/
namespace T22.Price.Chart.Fit
open Lean Elab Term

private partial def unpack (b : ByteArray) (a n : Nat) : Option Nat := do
  if n = 1 then
    CAP.Transport.hexValue b a (a+8)
  else
    let m := n/2
    let x ← unpack b a m
    let y ← unpack b (a+m*8) (n-m)
    return (x <<< (64*(n-m))) ||| y

elab "chartLanes% " data:str : term => do
  let bs := data.getString.toUTF8
  if bs.size != 8*12*216 then throwError "unexpected chart length"
  let some x := unpack bs 0 (12*216) | throwError "invalid chart entry"
  return mkRawNatLit x

end T22.Price.Chart.Fit
