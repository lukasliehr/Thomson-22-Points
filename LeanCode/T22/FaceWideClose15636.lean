import T22.FaceMarkedConclusion
import T22.FaceWideRun15636
import T22.RankWideProof15636
import T22.RefWideGate15
import T22.MomentWideBound15636

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15636 : ∀ j, Piece.costs wideWitness15636 j = true := by decide +kernel
private theorem sum15636 : Piece.enough book15636 job15636 wideUnits15636 := by unfold Piece.enough;decide +kernel

theorem closed15636 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15636) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15636 h
  have f : Forced Y (Census.weak.row 15636) wideWord15636 := wideForced15636
  have hc : Endgame.Holds (Endgame.marking job15636.mesh Y) job15636.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15636 job15636 wideBank15636 wideExtra15636 wideUnits15636 s hc wideRows15636
    paid15636 sum15636 costs15636 (Tight.scanned book15636 job15636 allowance15636 s wideRows15636 (by decide +kernel) scan15636)
    (Piece.gate_total job15636 rfl rfl s (wideGateNonneg15636 s)) rfl
    (wideChecked15636 s f) (wideBound15636 s)

#print axioms closed15636
end T22.Price.Wide
