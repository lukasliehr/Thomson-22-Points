import Lean.Elab.Term
import CAP.Subdivision.BernKernel

/-! Compute candidate intermediate arrays as natural-number literals. Each
use in the Bernstein proof requires a separate kernel equality. The
elaborator is only a space-saving alternative to storing repeated hex dumps. -/
namespace T22.Force.Propose
open Lean Elab Term

def step (op n V c w q x : Nat) : Nat := Id.run do
  let m := n+1
  let a := op % 3
  let W := V*m^a
  let rows := m^(2-a)
  let mask := ((1 <<< W) - 1) * (((1 <<< (W*m*rows))-1) / ((1 <<< (W*m))-1))
  let mut acc := 0
  let mut p := 1
  for j in [:m] do
    if op < 3 then
      let part := (x >>> (W * (n-j))) &&& mask
      acc := c * acc + w * (acc <<< W) + part * p
      p := p * q
    else
      acc := acc + (acc <<< W) + (x &&& (mask <<< (W*j)))
  return acc

elab "stage% " op:num n:num v:num c:num w:num q:num z:ident : term => do
  let info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo z)
  let some body := info.value? | throwError "expected a definition"
  let some y := body.rawNatLit? | throwError "expected a Nat literal"
  return mkRawNatLit (step op.getNat n.getNat v.getNat c.getNat w.getNat q.getNat y)

elab "start% " n:num v:num h:num : term => do
  let N := (n.getNat+1)^3
  let W := v.getNat
  let shift := h.getNat - 1
  return mkRawNatLit ((((1 <<< (W*N))-1) / ((1 <<< W)-1)) <<< shift)

end T22.Force.Propose
