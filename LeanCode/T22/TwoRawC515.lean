import T22.TwoRawC515Size

namespace T22.Two.Program.C515
open ForcePlain
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem value : signedOK cfg raw c e = true := by decide +kernel

theorem equality : (cosShort w515).agreesR cfg raw denom = true :=
  rawCheck (a := a) (p := cfg) (d := denom) (s := raw) sizes value

theorem identity (x y z : ℝ) : cosine w515 z x y = pEval cfg raw x y z / (denom:ℝ) :=
  fromShort positive equality x y z

end T22.Two.Program.C515
