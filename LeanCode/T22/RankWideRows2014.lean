import T22.RankWideData2014
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem wideRows2014 : validStore wideWitness2014.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
