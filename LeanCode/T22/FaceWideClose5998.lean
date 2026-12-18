import T22.FaceMarkedConclusion
import T22.FaceWideRun5998
import T22.RankWideProof5998
import T22.RefWideGate6
import T22.MomentWideBound5998

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5998 : ∀ j, Piece.costs wideWitness5998 j = true := by decide +kernel
private theorem sum5998 : Piece.enough book5998 job5998 wideUnits5998 := by unfold Piece.enough;decide +kernel

theorem closed5998 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5998) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5998 h
  have f : Forced Y (Census.weak.row 5998) wideWord5998 := wideForced5998
  have hc : Endgame.Holds (Endgame.marking job5998.mesh Y) job5998.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5998 job5998 wideBank5998 wideExtra5998 wideUnits5998 s hc wideRows5998
    paid5998 sum5998 costs5998 (Tight.scanned book5998 job5998 allowance5998 s wideRows5998 (by decide +kernel) scan5998)
    (Piece.gate_total job5998 rfl rfl s (wideGateNonneg5998 s)) rfl
    (wideChecked5998 s f) (wideBound5998 s)

#print axioms closed5998
end T22.Price.Wide
