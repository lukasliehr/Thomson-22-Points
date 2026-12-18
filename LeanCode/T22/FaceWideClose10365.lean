import T22.FaceMarkedConclusion
import T22.FaceWideRun10365
import T22.RankWideProof10365
import T22.RefWideGate10
import T22.MomentWideBound10365

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10365 : ∀ j, Piece.costs wideWitness10365 j = true := by decide +kernel
private theorem sum10365 : Piece.enough book10365 job10365 wideUnits10365 := by unfold Piece.enough;decide +kernel

theorem closed10365 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10365) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10365 h
  have f : Forced Y (Census.weak.row 10365) wideWord10365 := wideForced10365
  have hc : Endgame.Holds (Endgame.marking job10365.mesh Y) job10365.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10365 job10365 wideBank10365 wideExtra10365 wideUnits10365 s hc wideRows10365
    paid10365 sum10365 costs10365 (Tight.scanned book10365 job10365 allowance10365 s wideRows10365 (by decide +kernel) scan10365)
    (Piece.gate_total job10365 rfl rfl s (wideGateNonneg10365 s)) rfl
    (wideChecked10365 s f) (wideBound10365 s)

#print axioms closed10365
end T22.Price.Wide
