import T22.FaceMarkedConclusion
import T22.FaceWideRun15540
import T22.RankWideProof15540
import T22.RefWideGate14
import T22.MomentWideBound15540

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15540 : ∀ j, Piece.costs wideWitness15540 j = true := by decide +kernel
private theorem sum15540 : Piece.enough book15540 job15540 wideUnits15540 := by unfold Piece.enough;decide +kernel

theorem closed15540 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15540) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15540 h
  have f : Forced Y (Census.weak.row 15540) wideWord15540 := wideForced15540
  have hc : Endgame.Holds (Endgame.marking job15540.mesh Y) job15540.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15540 job15540 wideBank15540 wideExtra15540 wideUnits15540 s hc wideRows15540
    paid15540 sum15540 costs15540 (Tight.scanned book15540 job15540 allowance15540 s wideRows15540 (by decide +kernel) scan15540)
    (Piece.gate_total job15540 rfl rfl s (wideGateNonneg15540 s)) rfl
    (wideChecked15540 s f) (wideBound15540 s)

#print axioms closed15540
end T22.Price.Wide
