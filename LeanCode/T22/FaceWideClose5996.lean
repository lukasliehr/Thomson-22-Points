import T22.FaceMarkedConclusion
import T22.FaceWideRun5996
import T22.RankWideProof5996
import T22.RefWideGate5
import T22.MomentWideBound5996

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5996 : ∀ j, Piece.costs wideWitness5996 j = true := by decide +kernel
private theorem sum5996 : Piece.enough book5996 job5996 wideUnits5996 := by unfold Piece.enough;decide +kernel

theorem closed5996 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5996) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5996 h
  have f : Forced Y (Census.weak.row 5996) wideWord5996 := wideForced5996
  have hc : Endgame.Holds (Endgame.marking job5996.mesh Y) job5996.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5996 job5996 wideBank5996 wideExtra5996 wideUnits5996 s hc wideRows5996
    paid5996 sum5996 costs5996 (Tight.scanned book5996 job5996 allowance5996 s wideRows5996 (by decide +kernel) scan5996)
    (Piece.gate_total job5996 rfl rfl s (wideGateNonneg5996 s)) rfl
    (wideChecked5996 s f) (wideBound5996 s)

#print axioms closed5996
end T22.Price.Wide
