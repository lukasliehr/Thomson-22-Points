import T22.RankMarkedData10
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem rows10 : validStore witness10.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
