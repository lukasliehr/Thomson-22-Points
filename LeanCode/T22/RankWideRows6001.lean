import T22.RankWideData6001
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem wideRows6001 : validStore wideWitness6001.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
