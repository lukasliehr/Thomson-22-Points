import T22.RankMirror
import T22.RankBox0

namespace T22.RankBern.Side0
open T22.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false

theorem detIdentity : (Symbol.negGram .far .far .far 0).agrees box negDet scale = true :=
  by decide +kernel

noncomputable def model := Symbol.compact .far .far .far

theorem sizes : model.sane box slack scale = true := by decide +kernel
theorem words : Symbolic.Poly.signedOK box slack (model.small scale) (model.cleared scale) = true :=
  by decide +kernel

theorem slackIdentity : model.agrees box slack scale = true := Fraction.of_signed sizes words

theorem bound : Sides.Proven .far .far .far 0 := by
  simpa only [show ((0:ℕ):ℝ)/1000000 = 0 by norm_num] using!
    Symbol.compact_bind sign detIdentity (show (Symbol.compact .far .far .far).agrees box slack scale = true from slackIdentity)

#print axioms bound
end T22.RankBern.Side0
