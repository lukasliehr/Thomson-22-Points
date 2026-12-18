import T22.FaceMarkedConclusion
import T22.FaceWideRun15461
import T22.RankWideProof15461
import T22.RefWideGate14
import T22.MomentWideBound15461

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15461 : ∀ j, Piece.costs wideWitness15461 j = true := by decide +kernel
private theorem sum15461 : Piece.enough book15461 job15461 wideUnits15461 := by unfold Piece.enough;decide +kernel

theorem closed15461 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15461) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15461 h
  have f : Forced Y (Census.weak.row 15461) wideWord15461 := wideForced15461
  have hc : Endgame.Holds (Endgame.marking job15461.mesh Y) job15461.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15461 job15461 wideBank15461 wideExtra15461 wideUnits15461 s hc wideRows15461
    paid15461 sum15461 costs15461 (Tight.scanned book15461 job15461 allowance15461 s wideRows15461 (by decide +kernel) scan15461)
    (Piece.gate_total job15461 rfl rfl s (wideGateNonneg15461 s)) rfl
    (wideChecked15461 s f) (wideBound15461 s)

#print axioms closed15461
end T22.Price.Wide
