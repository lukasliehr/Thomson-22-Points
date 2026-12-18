import T22.FaceMarkedConclusion
import T22.FaceWideRun15604
import T22.RankWideProof15604
import T22.RefWideGate15
import T22.MomentWideBound15604

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15604 : ∀ j, Piece.costs wideWitness15604 j = true := by decide +kernel
private theorem sum15604 : Piece.enough book15604 job15604 wideUnits15604 := by unfold Piece.enough;decide +kernel

theorem closed15604 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15604) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15604 h
  have f : Forced Y (Census.weak.row 15604) wideWord15604 := wideForced15604
  have hc : Endgame.Holds (Endgame.marking job15604.mesh Y) job15604.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15604 job15604 wideBank15604 wideExtra15604 wideUnits15604 s hc wideRows15604
    paid15604 sum15604 costs15604 (Tight.scanned book15604 job15604 allowance15604 s wideRows15604 (by decide +kernel) scan15604)
    (Piece.gate_total job15604 rfl rfl s (wideGateNonneg15604 s)) rfl
    (wideChecked15604 s f) (wideBound15604 s)

#print axioms closed15604
end T22.Price.Wide
