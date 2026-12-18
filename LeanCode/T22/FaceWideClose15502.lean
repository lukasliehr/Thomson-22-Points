import T22.FaceMarkedConclusion
import T22.FaceWideRun15502
import T22.RankWideProof15502
import T22.RefWideGate14
import T22.MomentWideBound15502

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15502 : ∀ j, Piece.costs wideWitness15502 j = true := by decide +kernel
private theorem sum15502 : Piece.enough book15502 job15502 wideUnits15502 := by unfold Piece.enough;decide +kernel

theorem closed15502 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15502) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15502 h
  have f : Forced Y (Census.weak.row 15502) wideWord15502 := wideForced15502
  have hc : Endgame.Holds (Endgame.marking job15502.mesh Y) job15502.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15502 job15502 wideBank15502 wideExtra15502 wideUnits15502 s hc wideRows15502
    paid15502 sum15502 costs15502 (Tight.scanned book15502 job15502 allowance15502 s wideRows15502 (by decide +kernel) scan15502)
    (Piece.gate_total job15502 rfl rfl s (wideGateNonneg15502 s)) rfl
    (wideChecked15502 s f) (wideBound15502 s)

#print axioms closed15502
end T22.Price.Wide
