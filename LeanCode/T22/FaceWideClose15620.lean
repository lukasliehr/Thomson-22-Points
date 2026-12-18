import T22.FaceMarkedConclusion
import T22.FaceWideRun15620
import T22.RankWideProof15620
import T22.RefWideGate15
import T22.MomentWideBound15620

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15620 : ∀ j, Piece.costs wideWitness15620 j = true := by decide +kernel
private theorem sum15620 : Piece.enough book15620 job15620 wideUnits15620 := by unfold Piece.enough;decide +kernel

theorem closed15620 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15620) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15620 h
  have f : Forced Y (Census.weak.row 15620) wideWord15620 := wideForced15620
  have hc : Endgame.Holds (Endgame.marking job15620.mesh Y) job15620.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15620 job15620 wideBank15620 wideExtra15620 wideUnits15620 s hc wideRows15620
    paid15620 sum15620 costs15620 (Tight.scanned book15620 job15620 allowance15620 s wideRows15620 (by decide +kernel) scan15620)
    (Piece.gate_total job15620 rfl rfl s (wideGateNonneg15620 s)) rfl
    (wideChecked15620 s f) (wideBound15620 s)

#print axioms closed15620
end T22.Price.Wide
