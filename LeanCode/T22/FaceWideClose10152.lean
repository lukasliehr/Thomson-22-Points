import T22.FaceMarkedConclusion
import T22.FaceWideRun10152
import T22.RankWideProof10152
import T22.RefWideGate9
import T22.MomentWideBound10152

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10152 : ∀ j, Piece.costs wideWitness10152 j = true := by decide +kernel
private theorem sum10152 : Piece.enough book10152 job10152 wideUnits10152 := by unfold Piece.enough;decide +kernel

theorem closed10152 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10152) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10152 h
  have f : Forced Y (Census.weak.row 10152) wideWord10152 := wideForced10152
  have hc : Endgame.Holds (Endgame.marking job10152.mesh Y) job10152.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10152 job10152 wideBank10152 wideExtra10152 wideUnits10152 s hc wideRows10152
    paid10152 sum10152 costs10152 (Tight.scanned book10152 job10152 allowance10152 s wideRows10152 (by decide +kernel) scan10152)
    (Piece.gate_total job10152 rfl rfl s (wideGateNonneg10152 s)) rfl
    (wideChecked10152 s f) (wideBound10152 s)

#print axioms closed10152
end T22.Price.Wide
