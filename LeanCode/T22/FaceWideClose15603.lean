import T22.FaceMarkedConclusion
import T22.FaceWideRun15603
import T22.RankWideProof15603
import T22.RefWideGate15
import T22.MomentWideBound15603

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15603 : ∀ j, Piece.costs wideWitness15603 j = true := by decide +kernel
private theorem sum15603 : Piece.enough book15603 job15603 wideUnits15603 := by unfold Piece.enough;decide +kernel

theorem closed15603 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15603) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15603 h
  have f : Forced Y (Census.weak.row 15603) wideWord15603 := wideForced15603
  have hc : Endgame.Holds (Endgame.marking job15603.mesh Y) job15603.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15603 job15603 wideBank15603 wideExtra15603 wideUnits15603 s hc wideRows15603
    paid15603 sum15603 costs15603 (Tight.scanned book15603 job15603 allowance15603 s wideRows15603 (by decide +kernel) scan15603)
    (Piece.gate_total job15603 rfl rfl s (wideGateNonneg15603 s)) rfl
    (wideChecked15603 s f) (wideBound15603 s)

#print axioms closed15603
end T22.Price.Wide
