import T22.FaceMarkedConclusion
import T22.FaceWideRun5192
import T22.RankWideProof5192
import T22.RefWideGate5
import T22.MomentWideBound5192

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5192 : ∀ j, Piece.costs wideWitness5192 j = true := by decide +kernel
private theorem sum5192 : Piece.enough book5192 job5192 wideUnits5192 := by unfold Piece.enough;decide +kernel

theorem closed5192 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5192) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5192 h
  have f : Forced Y (Census.weak.row 5192) wideWord5192 := wideForced5192
  have hc : Endgame.Holds (Endgame.marking job5192.mesh Y) job5192.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5192 job5192 wideBank5192 wideExtra5192 wideUnits5192 s hc wideRows5192
    paid5192 sum5192 costs5192 (Tight.scanned book5192 job5192 allowance5192 s wideRows5192 (by decide +kernel) scan5192)
    (Piece.gate_total job5192 rfl rfl s (wideGateNonneg5192 s)) rfl
    (wideChecked5192 s f) (wideBound5192 s)

#print axioms closed5192
end T22.Price.Wide
