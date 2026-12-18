import T22.PregraphInsertRaw110Size

noncomputable section
namespace T22.Pregraph.Insert.Raw.K110
open CAP CAP.Bernstein
open ForceCross (R stretch)
open T22.Force.Poly
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem value : signedOK test reduced c e = true := by decide +kernel

theorem equality : (form true false).agreesR test reduced denom = true :=
  checked (a := p) (p := test) (d := denom) (s := reduced) sizes value

theorem identity (x y z : ℝ) :
    angular true false x y z = pEval cfg raw x y z / (denom:ℝ) :=
  from_form (v := vm) (h := height) (x := raw) (by decide) (by decide)
    positive data thin equality x y z

end T22.Pregraph.Insert.Raw.K110
