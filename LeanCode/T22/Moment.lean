import T22.MomentBank
import T22.MomentSample
import T22.FinalRows

/-! §§7–8. Each C16 or C17 check has a concrete, kernel-verified
constant and absolute residual budget. The remaining obligations for
each check are the identities connecting its factors and weights to
these coefficients and to the labelled configuration. -/
noncomputable section
namespace T22.Moment
open Endgame Census

def Certificates : Prop :=
  ∀ (r : Row) (c : Condition) (a : Checked), (c,a) ∈ jobs r →
    ∃ s : Sheet, Valid a.receipt s ∧
      ∀ Y : Config, State Y (graph r) → Drawing.Numerical Y → Realizes r.mesh Y →
        Holds (marking r.mesh Y) c → Model c (marking r.mesh Y) a.receipt s Y

theorem comparisons (h : Certificates) (r : Row) (Y : Config)
    (hst : State Y (graph r)) (hn : Drawing.Numerical Y) (hr : Realizes r.mesh Y)
    (c : Condition) (hc : c ∈ r.rules) (he : Holds (marking r.mesh Y) c) :
    ceiling < energy Y :=
  let ⟨a,hj⟩ := assigned hc
  let ⟨_,hs,hm⟩ := h r c a hj
  comparison a.valid hs hst.minimal.1 he (hm Y hst hn hr he)

end T22.Moment
