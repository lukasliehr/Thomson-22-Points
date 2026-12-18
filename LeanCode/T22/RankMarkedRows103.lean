import T22.RankMarkedData103
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem rows103 : validStore witness103.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
