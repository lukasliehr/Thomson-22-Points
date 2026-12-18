import T22.FaceMarkedConclusion
import T22.FaceWideRun14096
import T22.RankWideProof14096
import T22.RefWideGate12
import T22.MomentWideBound14096

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14096 : ∀ j, Piece.costs wideWitness14096 j = true := by decide +kernel
private theorem sum14096 : Piece.enough book14096 job14096 wideUnits14096 := by unfold Piece.enough;decide +kernel

theorem closed14096 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14096) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14096 h
  have f : Forced Y (Census.weak.row 14096) wideWord14096 := wideForced14096
  have hc : Endgame.Holds (Endgame.marking job14096.mesh Y) job14096.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14096 job14096 wideBank14096 wideExtra14096 wideUnits14096 s hc wideRows14096
    paid14096 sum14096 costs14096 (Tight.scanned book14096 job14096 allowance14096 s wideRows14096 (by decide +kernel) scan14096)
    (Piece.gate_total job14096 rfl rfl s (wideGateNonneg14096 s)) rfl
    (wideChecked14096 s f) (wideBound14096 s)

#print axioms closed14096
end T22.Price.Wide
