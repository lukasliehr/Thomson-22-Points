import T22.FaceMarkedConclusion
import T22.FaceWideRun15639
import T22.RankWideProof15639
import T22.RefWideGate0
import T22.MomentWideBound15639

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15639 : ∀ j, Piece.costs wideWitness15639 j = true := by decide +kernel
private theorem sum15639 : Piece.enough book15639 job15639 wideUnits15639 := by unfold Piece.enough;decide +kernel

theorem closed15639 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15639) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15639 h
  have f : Forced Y (Census.weak.row 15639) wideWord15639 := wideForced15639
  have hc : Endgame.Holds (Endgame.marking job15639.mesh Y) job15639.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15639 job15639 wideBank15639 wideExtra15639 wideUnits15639 s hc wideRows15639
    paid15639 sum15639 costs15639 (Tight.scanned book15639 job15639 allowance15639 s wideRows15639 (by decide +kernel) scan15639)
    (Piece.gate_total job15639 rfl rfl s (wideGateNonneg15639 s)) rfl
    (wideChecked15639 s f) (wideBound15639 s)

#print axioms closed15639
end T22.Price.Wide
