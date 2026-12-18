import T22.RankSigned
import T22.RankBox2

namespace T22.RankBern.Side2
open T22.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false

theorem detIdentity : (Symbol.negGram .far .edge .edge 0).agrees box negDet scale = true :=
  by decide +kernel

noncomputable def model := Symbol.slack .far .edge .edge

theorem sizes : model.sane box slack scale = true := by decide +kernel
theorem words : Symbolic.Poly.signedOK box slack (model.small scale) (model.cleared scale) = true :=
  by decide +kernel

theorem slackIdentity : model.agrees box slack scale = true := Fraction.of_signed sizes words

theorem bound : Sides.Proven .far .edge .edge 0 := by
  simpa only [show ((0:ℕ):ℝ)/1000000 = 0 by norm_num] using!
    Symbol.bind sign detIdentity (show (Symbol.slack .far .edge .edge).agrees box slack scale = true from slackIdentity)

#print axioms bound
end T22.RankBern.Side2
