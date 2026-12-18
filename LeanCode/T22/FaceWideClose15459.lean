import T22.FaceMarkedConclusion
import T22.FaceWideRun15459
import T22.RankWideProof15459
import T22.RefWideGate14
import T22.MomentWideBound15459

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15459 : ∀ j, Piece.costs wideWitness15459 j = true := by decide +kernel
private theorem sum15459 : Piece.enough book15459 job15459 wideUnits15459 := by unfold Piece.enough;decide +kernel

theorem closed15459 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15459) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15459 h
  have f : Forced Y (Census.weak.row 15459) wideWord15459 := wideForced15459
  have hc : Endgame.Holds (Endgame.marking job15459.mesh Y) job15459.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15459 job15459 wideBank15459 wideExtra15459 wideUnits15459 s hc wideRows15459
    paid15459 sum15459 costs15459 (Tight.scanned book15459 job15459 allowance15459 s wideRows15459 (by decide +kernel) scan15459)
    (Piece.gate_total job15459 rfl rfl s (wideGateNonneg15459 s)) rfl
    (wideChecked15459 s f) (wideBound15459 s)

#print axioms closed15459
end T22.Price.Wide
