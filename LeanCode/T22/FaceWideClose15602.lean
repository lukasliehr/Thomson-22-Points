import T22.FaceMarkedConclusion
import T22.FaceWideRun15602
import T22.RankWideProof15602
import T22.RefWideGate14
import T22.MomentWideBound15602

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15602 : ∀ j, Piece.costs wideWitness15602 j = true := by decide +kernel
private theorem sum15602 : Piece.enough book15602 job15602 wideUnits15602 := by unfold Piece.enough;decide +kernel

theorem closed15602 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15602) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15602 h
  have f : Forced Y (Census.weak.row 15602) wideWord15602 := wideForced15602
  have hc : Endgame.Holds (Endgame.marking job15602.mesh Y) job15602.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15602 job15602 wideBank15602 wideExtra15602 wideUnits15602 s hc wideRows15602
    paid15602 sum15602 costs15602 (Tight.scanned book15602 job15602 allowance15602 s wideRows15602 (by decide +kernel) scan15602)
    (Piece.gate_total job15602 rfl rfl s (wideGateNonneg15602 s)) rfl
    (wideChecked15602 s f) (wideBound15602 s)

#print axioms closed15602
end T22.Price.Wide
