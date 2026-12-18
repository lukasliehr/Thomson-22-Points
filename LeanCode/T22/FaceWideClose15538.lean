import T22.FaceMarkedConclusion
import T22.FaceWideRun15538
import T22.RankWideProof15538
import T22.RefWideGate14
import T22.MomentWideBound15538

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15538 : ∀ j, Piece.costs wideWitness15538 j = true := by decide +kernel
private theorem sum15538 : Piece.enough book15538 job15538 wideUnits15538 := by unfold Piece.enough;decide +kernel

theorem closed15538 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15538) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15538 h
  have f : Forced Y (Census.weak.row 15538) wideWord15538 := wideForced15538
  have hc : Endgame.Holds (Endgame.marking job15538.mesh Y) job15538.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15538 job15538 wideBank15538 wideExtra15538 wideUnits15538 s hc wideRows15538
    paid15538 sum15538 costs15538 (Tight.scanned book15538 job15538 allowance15538 s wideRows15538 (by decide +kernel) scan15538)
    (Piece.gate_total job15538 rfl rfl s (wideGateNonneg15538 s)) rfl
    (wideChecked15538 s f) (wideBound15538 s)

#print axioms closed15538
end T22.Price.Wide
