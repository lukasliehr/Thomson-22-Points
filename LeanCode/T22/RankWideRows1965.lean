import T22.RankWideData1965
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem wideRows1965 : validStore wideWitness1965.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
