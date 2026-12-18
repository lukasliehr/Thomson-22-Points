import T22.RankMarkedData12
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem rows12 : validStore witness12.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
