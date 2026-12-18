import T22.ForceLanes
import T22.ForcePropose

/-! Propose a downward-rounded Bernstein array in the smaller width.
The exact comparison against the original monomial data is mandatory. -/
namespace T22.Force.UnitLanes
open Lean Elab Term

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


elab "cubeLanes% " n:num v:num h:num w:num a:num d:num word:ident : term => do
  let x ← literal word
  let N := n.getNat
  let V := v.getNat
  let bias := (((1 <<< (V*(N+1)^3))-1)/((1 <<< V)-1)) <<< (h.getNat-1)
  let J := (1 + (1 <<< V))^N * (1 + (1 <<< (V*(N+1))))^N * (1 + (1 <<< (V*(N+1)^2)))^N
  let asc := fun q => Propose.step 5 N V 0 1 1
    (Propose.step 4 N V 0 1 1 (Propose.step 3 N V 0 1 1 q))
  let shifted := asc x + a.getNat*d.getNat*J - asc bias
  return mkRawNatLit (compact V w.getNat d.getNat ((N+1)^3) shifted)

end T22.Force.UnitLanes
