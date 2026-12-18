import T22.FaceMarkedConclusion
import T22.FaceWideRun412
import T22.RankWideProof412
import T22.RefWideGate2
import T22.MomentWideBound412

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid412 : ∀ j, Piece.costs wideWitness412 j = true := by decide +kernel
private theorem sum412 : Piece.enough book412 job412 wideUnits412 := by unfold Piece.enough;decide +kernel

theorem closed412 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 412) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup412 h
  have f : Forced Y (Census.weak.row 412) wideWord412 := wideForced412
  have hc : Endgame.Holds (Endgame.marking job412.mesh Y) job412.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book412 job412 wideBank412 wideExtra412 wideUnits412 s hc wideRows412
    paid412 sum412 costs412 (Tight.scanned book412 job412 allowance412 s wideRows412 (by decide +kernel) scan412)
    (Piece.gate_total job412 rfl rfl s (wideGateNonneg412 s)) rfl
    (wideChecked412 s f) (wideBound412 s)

#print axioms closed412
end T22.Price.Wide
