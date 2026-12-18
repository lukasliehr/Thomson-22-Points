import T22.FaceMarkedConclusion
import T22.FaceWideRun456
import T22.RankWideProof456
import T22.RefWideGate2
import T22.MomentWideBound456

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid456 : ∀ j, Piece.costs wideWitness456 j = true := by decide +kernel
private theorem sum456 : Piece.enough book456 job456 wideUnits456 := by unfold Piece.enough;decide +kernel

theorem closed456 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 456) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup456 h
  have f : Forced Y (Census.weak.row 456) wideWord456 := wideForced456
  have hc : Endgame.Holds (Endgame.marking job456.mesh Y) job456.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book456 job456 wideBank456 wideExtra456 wideUnits456 s hc wideRows456
    paid456 sum456 costs456 (Tight.scanned book456 job456 allowance456 s wideRows456 (by decide +kernel) scan456)
    (Piece.gate_total job456 rfl rfl s (wideGateNonneg456 s)) rfl
    (wideChecked456 s f) (wideBound456 s)

#print axioms closed456
end T22.Price.Wide
