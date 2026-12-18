import Lean.Elab.Term
import CAPNumeral.Hex

/-! Compression of the trivariate witnesses at source level.
Only Lean natural-number literals leave the elaborator. All checks use
the ordinary kernel equations on the resulting words. -/
namespace T22.Force.Lanes
open Lean Elab Term

/-- Index and packed differences to the default bias word. Each record has
a four-hex-digit position and a fixed number of hex digits for the value. -/
private partial def readSparse (bs : ByteArray) (w digits start len : Nat) :
    Option (Nat × Nat) := do
  if len = 0 then return (0,0)
  if len = 1 then
    let i ← CAP.Transport.hexValue bs start (start + 4)
    let x ← CAP.Transport.hexValue bs (start + 4) (start + 4 + digits)
    return (i,x)
  let k := len/2
  let (i,x) ← readSparse bs w digits start k
  let (j,y) ← readSparse bs w digits (start + k*(digits+4)) (len-k)
  guard (i < j)
  return (i,x + (y <<< ((j-i)*w)))

elab "sparseLanes% " n:num w:num h:num data:str : term => do
  let bs := data.getString.toUTF8
  let digits := (h.getNat+3)/4
  let width := w.getNat
  let span := (n.getNat+1)^3
  if bs.size % (digits+4) != 0 then throwError "invalid sparse word length"
  let some (i,x) := readSparse bs width digits 0 (bs.size / (digits+4))
    | throwError "invalid sparse coefficient encoding"
  let bias := (((1 <<< (width*span))-1)/((1 <<< width)-1)) <<< (h.getNat-1)
  return mkRawNatLit (bias ^^^ (x <<< (width*i)))

/-- Round each translated Bernstein coefficient down and change bit width. -/
private partial def compact (width stride scale n x : Nat) : Nat :=
  if n = 1 then x/scale else
    let k := n/2
    let left := compact width stride scale k (x &&& ((1 <<< (k*width))-1))
    let right := compact width stride scale (n-k) (x >>> (k*width))
    left + (right <<< (k*stride))

private def literal (id : Syntax) : TermElabM Nat := do
  let info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo id)
  let some body := info.value? | throwError "expected a definition"
  let some y := body.rawNatLit? | throwError "expected a Nat literal"
  return y

elab "narrowLanes% " n:num v:num w:num a:num d:num pos:ident neg:ident : term => do
  let x ← literal pos
  let y ← literal neg
  let N := n.getNat
  let V := v.getNat
  let J := (1 + (1 <<< V))^N * (1 + (1 <<< (V*(N+1))))^N * (1 + (1 <<< (V*(N+1)^2)))^N
  let shifted := x + a.getNat*d.getNat*J - y
  return mkRawNatLit (compact V w.getNat d.getNat ((N+1)^3) shifted)

end T22.Force.Lanes
