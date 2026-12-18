import T22.RankMarkedData3
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem rows3 : validStore witness3.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
