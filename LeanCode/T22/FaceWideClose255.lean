import T22.FaceMarkedConclusion
import T22.FaceWideRun255
import T22.RankWideProof255
import T22.RefWideGate0
import T22.MomentWideBound255

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid255 : ∀ j, Piece.costs wideWitness255 j = true := by decide +kernel
private theorem sum255 : Piece.enough book255 job255 wideUnits255 := by unfold Piece.enough;decide +kernel

theorem closed255 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 255) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup255 h
  have f : Forced Y (Census.weak.row 255) wideWord255 := wideForced255
  have hc : Endgame.Holds (Endgame.marking job255.mesh Y) job255.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book255 job255 wideBank255 wideExtra255 wideUnits255 s hc wideRows255
    paid255 sum255 costs255 (Tight.scanned book255 job255 allowance255 s wideRows255 (by decide +kernel) scan255)
    (Piece.gate_total job255 rfl rfl s (wideGateNonneg255 s)) rfl
    (wideChecked255 s f) (wideBound255 s)

#print axioms closed255
end T22.Price.Wide
