import T22.ForcePlain
import T22.TwoJoinedC22U
import T22.TwoJoinedC22C
import T22.TwoJoined00U
import T22.TwoJoined00L
import T22.TwoJoined01U
import T22.TwoJoined01L
import T22.TwoJoined02U
import T22.TwoJoined02L
import T22.TwoJoined11U
import T22.TwoJoined11L
import T22.TwoJoined12U
import T22.TwoJoined12L
import T22.TwoJoined22U
import T22.TwoJoined22L

/-! The common-normal and both unrestricted signs now hold across the
whole product interval. Join them with the thirty ordinary chart checks. -/
namespace T22.Two
open Program

theorem charts : Collection :=
  ⟨⟨VerifiedC22U.chart, VerifiedC22C.chart⟩,
   ⟨Verified00U.chart, Verified00L.chart⟩, ⟨Verified01U.chart, Verified01L.chart⟩,
   ⟨Verified02U.chart, Verified02L.chart⟩, ⟨Verified11U.chart, Verified11L.chart⟩,
   ⟨Verified12U.chart, Verified12L.chart⟩, ⟨Verified22U.chart, Verified22L.chart⟩⟩

theorem closed {Y : Config} (ha : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ ceiling) :
    Force.Two Y := by_window ForcePlain.ordinary charts.window ha hs hu

#print axioms closed
end T22.Two
