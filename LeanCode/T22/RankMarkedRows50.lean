import T22.RankMarkedData50
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem rows50 : validStore witness50.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
