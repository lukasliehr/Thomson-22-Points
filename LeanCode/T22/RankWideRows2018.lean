import T22.RankWideData2018
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem wideRows2018 : validStore wideWitness2018.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
