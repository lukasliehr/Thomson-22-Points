import T22.RankMarkedData81
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem rows81 : validStore witness81.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
