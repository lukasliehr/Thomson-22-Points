import Lean.Elab.Term
import CAPNumeral.Hex

/-! Lossless transport of a sparse integer at a Kronecker point.
The resulting numeral is compared with the original circuit. -/
namespace T22.Labelled.Seal.Marked.Rapid
open Lean Elab Term

private def read (b : ByteArray) : Option Nat := do
  let some w := CAP.Transport.hexValue b 0 4 | none
  let some len := CAP.Transport.hexValue b 4 8 | none
  let mut t : Int := 0
  let mut i := 8
  for _ in [:len] do
    let some j := CAP.Transport.hexValue b i (i+4) | none
    let some n := CAP.Transport.hexValue b (i+4) (i+8) | none
    let some c := CAP.Transport.hexValue b (i+8) (i+8+n) | none
    let v : Int := (c >>> 1 : Nat)
    t := t + ((if c%2 = 0 then v else -v) <<< (j*w))
    i := i+8+n
  guard (i == b.size)
  return t.natAbs

elab "rimIndex% " s:str : term => do
  let some n := read s.getString.toUTF8 | throwError "invalid sparse input"
  return mkRawNatLit n

end T22.Labelled.Seal.Marked.Rapid
