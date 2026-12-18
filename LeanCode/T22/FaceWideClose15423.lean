import T22.FaceMarkedConclusion
import T22.FaceWideRun15423
import T22.RankWideProof15423
import T22.RefWideGate14
import T22.MomentWideBound15423

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15423 : ∀ j, Piece.costs wideWitness15423 j = true := by decide +kernel
private theorem sum15423 : Piece.enough book15423 job15423 wideUnits15423 := by unfold Piece.enough;decide +kernel

theorem closed15423 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15423) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15423 h
  have f : Forced Y (Census.weak.row 15423) wideWord15423 := wideForced15423
  have hc : Endgame.Holds (Endgame.marking job15423.mesh Y) job15423.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15423 job15423 wideBank15423 wideExtra15423 wideUnits15423 s hc wideRows15423
    paid15423 sum15423 costs15423 (Tight.scanned book15423 job15423 allowance15423 s wideRows15423 (by decide +kernel) scan15423)
    (Piece.gate_total job15423 rfl rfl s (wideGateNonneg15423 s)) rfl
    (wideChecked15423 s f) (wideBound15423 s)

#print axioms closed15423
end T22.Price.Wide
