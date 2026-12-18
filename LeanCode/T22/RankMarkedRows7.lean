import T22.RankMarkedData7
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem rows7 : validStore witness7.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
