import T22.RankMirror
import T22.RankBox3

namespace T22.RankBern.Side3
open T22.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false

theorem detIdentity : (Symbol.negGram .edge .strong .strong 667489).agrees box negDet scale = true :=
  by decide +kernel

noncomputable def model := Symbol.compact .edge .strong .strong

theorem sizes : model.sane box slack scale = true := by decide +kernel
theorem words : Symbolic.Poly.signedOK box slack (model.small scale) (model.cleared scale) = true :=
  by decide +kernel

theorem slackIdentity : model.agrees box slack scale = true := Fraction.of_signed sizes words

theorem bound : Sides.Proven .edge .strong .strong (0.817^2) := by
  simpa only [show ((667489:ℕ):ℝ)/1000000 = 0.817^2 by norm_num] using!
    Symbol.compact_bind sign detIdentity (show (Symbol.compact .edge .strong .strong).agrees box slack scale = true from slackIdentity)

#print axioms bound
end T22.RankBern.Side3
