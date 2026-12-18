import T22.FaceMarkedConclusion
import T22.FaceWideRun14173
import T22.RankWideProof14173
import T22.RefWideGate12
import T22.MomentWideBound14173

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14173 : ∀ j, Piece.costs wideWitness14173 j = true := by decide +kernel
private theorem sum14173 : Piece.enough book14173 job14173 wideUnits14173 := by unfold Piece.enough;decide +kernel

theorem closed14173 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14173) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14173 h
  have f : Forced Y (Census.weak.row 14173) wideWord14173 := wideForced14173
  have hc : Endgame.Holds (Endgame.marking job14173.mesh Y) job14173.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14173 job14173 wideBank14173 wideExtra14173 wideUnits14173 s hc wideRows14173
    paid14173 sum14173 costs14173 (Tight.scanned book14173 job14173 allowance14173 s wideRows14173 (by decide +kernel) scan14173)
    (Piece.gate_total job14173 rfl rfl s (wideGateNonneg14173 s)) rfl
    (wideChecked14173 s f) (wideBound14173 s)

#print axioms closed14173
end T22.Price.Wide
