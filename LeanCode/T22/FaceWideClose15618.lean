import T22.FaceMarkedConclusion
import T22.FaceWideRun15618
import T22.RankWideProof15618
import T22.RefWideGate15
import T22.MomentWideBound15618

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid15618 : ∀ j, Piece.costs wideWitness15618 j = true := by decide +kernel
private theorem sum15618 : Piece.enough book15618 job15618 wideUnits15618 := by unfold Piece.enough;decide +kernel

theorem closed15618 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 15618) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup15618 h
  have f : Forced Y (Census.weak.row 15618) wideWord15618 := wideForced15618
  have hc : Endgame.Holds (Endgame.marking job15618.mesh Y) job15618.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book15618 job15618 wideBank15618 wideExtra15618 wideUnits15618 s hc wideRows15618
    paid15618 sum15618 costs15618 (Tight.scanned book15618 job15618 allowance15618 s wideRows15618 (by decide +kernel) scan15618)
    (Piece.gate_total job15618 rfl rfl s (wideGateNonneg15618 s)) rfl
    (wideChecked15618 s f) (wideBound15618 s)

#print axioms closed15618
end T22.Price.Wide
