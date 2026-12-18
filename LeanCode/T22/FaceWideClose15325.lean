import T22.FaceMarkedConclusion
import T22.FaceWideRun15325
import T22.RankWideProof15325
import T22.RefWideGate13
import T22.MomentWideBound15325

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15325 : ∀ j, Piece.costs wideWitness15325 j = true := by decide +kernel
private theorem sum15325 : Piece.enough book15325 job15325 wideUnits15325 := by unfold Piece.enough;decide +kernel

theorem closed15325 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15325) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15325 h
  have f : Forced Y (Census.weak.row 15325) wideWord15325 := wideForced15325
  have hc : Endgame.Holds (Endgame.marking job15325.mesh Y) job15325.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15325 job15325 wideBank15325 wideExtra15325 wideUnits15325 s hc wideRows15325
    paid15325 sum15325 costs15325 (Tight.scanned book15325 job15325 allowance15325 s wideRows15325 (by decide +kernel) scan15325)
    (Piece.gate_total job15325 rfl rfl s (wideGateNonneg15325 s)) rfl
    (wideChecked15325 s f) (wideBound15325 s)

#print axioms closed15325
end T22.Price.Wide
