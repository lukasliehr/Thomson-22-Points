import T22.FaceMarkedConclusion
import T22.FaceWideRun15612
import T22.RankWideProof15612
import T22.RefWideGate15
import T22.MomentWideBound15612

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15612 : ∀ j, Piece.costs wideWitness15612 j = true := by decide +kernel
private theorem sum15612 : Piece.enough book15612 job15612 wideUnits15612 := by unfold Piece.enough;decide +kernel

theorem closed15612 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15612) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15612 h
  have f : Forced Y (Census.weak.row 15612) wideWord15612 := wideForced15612
  have hc : Endgame.Holds (Endgame.marking job15612.mesh Y) job15612.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15612 job15612 wideBank15612 wideExtra15612 wideUnits15612 s hc wideRows15612
    paid15612 sum15612 costs15612 (Tight.scanned book15612 job15612 allowance15612 s wideRows15612 (by decide +kernel) scan15612)
    (Piece.gate_total job15612 rfl rfl s (wideGateNonneg15612 s)) rfl
    (wideChecked15612 s f) (wideBound15612 s)

#print axioms closed15612
end T22.Price.Wide
