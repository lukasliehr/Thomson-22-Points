import T22.FaceMarkedConclusion
import T22.FaceWideRun15470
import T22.RankWideProof15470
import T22.RefWideGate14
import T22.MomentWideBound15470

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15470 : ∀ j, Piece.costs wideWitness15470 j = true := by decide +kernel
private theorem sum15470 : Piece.enough book15470 job15470 wideUnits15470 := by unfold Piece.enough;decide +kernel

theorem closed15470 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15470) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15470 h
  have f : Forced Y (Census.weak.row 15470) wideWord15470 := wideForced15470
  have hc : Endgame.Holds (Endgame.marking job15470.mesh Y) job15470.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15470 job15470 wideBank15470 wideExtra15470 wideUnits15470 s hc wideRows15470
    paid15470 sum15470 costs15470 (Tight.scanned book15470 job15470 allowance15470 s wideRows15470 (by decide +kernel) scan15470)
    (Piece.gate_total job15470 rfl rfl s (wideGateNonneg15470 s)) rfl
    (wideChecked15470 s f) (wideBound15470 s)

#print axioms closed15470
end T22.Price.Wide
