import T22.FaceMarkedConclusion
import T22.FaceWideRun15576
import T22.RankWideProof15576
import T22.RefWideGate14
import T22.MomentWideBound15576

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15576 : ∀ j, Piece.costs wideWitness15576 j = true := by decide +kernel
private theorem sum15576 : Piece.enough book15576 job15576 wideUnits15576 := by unfold Piece.enough;decide +kernel

theorem closed15576 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15576) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15576 h
  have f : Forced Y (Census.weak.row 15576) wideWord15576 := wideForced15576
  have hc : Endgame.Holds (Endgame.marking job15576.mesh Y) job15576.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15576 job15576 wideBank15576 wideExtra15576 wideUnits15576 s hc wideRows15576
    paid15576 sum15576 costs15576 (Tight.scanned book15576 job15576 allowance15576 s wideRows15576 (by decide +kernel) scan15576)
    (Piece.gate_total job15576 rfl rfl s (wideGateNonneg15576 s)) rfl
    (wideChecked15576 s f) (wideBound15576 s)

#print axioms closed15576
end T22.Price.Wide
