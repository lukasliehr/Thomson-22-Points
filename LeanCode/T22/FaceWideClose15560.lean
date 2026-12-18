import T22.FaceMarkedConclusion
import T22.FaceWideRun15560
import T22.RankWideProof15560
import T22.RefWideGate14
import T22.MomentWideBound15560

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15560 : ∀ j, Piece.costs wideWitness15560 j = true := by decide +kernel
private theorem sum15560 : Piece.enough book15560 job15560 wideUnits15560 := by unfold Piece.enough;decide +kernel

theorem closed15560 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15560) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15560 h
  have f : Forced Y (Census.weak.row 15560) wideWord15560 := wideForced15560
  have hc : Endgame.Holds (Endgame.marking job15560.mesh Y) job15560.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15560 job15560 wideBank15560 wideExtra15560 wideUnits15560 s hc wideRows15560
    paid15560 sum15560 costs15560 (Tight.scanned book15560 job15560 allowance15560 s wideRows15560 (by decide +kernel) scan15560)
    (Piece.gate_total job15560 rfl rfl s (wideGateNonneg15560 s)) rfl
    (wideChecked15560 s f) (wideBound15560 s)

#print axioms closed15560
end T22.Price.Wide
