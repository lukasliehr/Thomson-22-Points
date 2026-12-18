import T22.RankMarkedData61
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem rows61 : validStore witness61.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
