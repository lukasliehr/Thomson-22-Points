import T22.FaceMarkedConclusion
import T22.FaceWideRun339
import T22.RankWideProof339
import T22.RefWideGate1
import T22.MomentWideBound339

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid339 : ∀ j, Piece.costs wideWitness339 j = true := by decide +kernel
private theorem sum339 : Piece.enough book339 job339 wideUnits339 := by unfold Piece.enough;decide +kernel

theorem closed339 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 339) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup339 h
  have f : Forced Y (Census.weak.row 339) wideWord339 := wideForced339
  have hc : Endgame.Holds (Endgame.marking job339.mesh Y) job339.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book339 job339 wideBank339 wideExtra339 wideUnits339 s hc wideRows339
    paid339 sum339 costs339 (Tight.scanned book339 job339 allowance339 s wideRows339 (by decide +kernel) scan339)
    (Piece.gate_total job339 rfl rfl s (wideGateNonneg339 s)) rfl
    (wideChecked339 s f) (wideBound339 s)

#print axioms closed339
end T22.Price.Wide
