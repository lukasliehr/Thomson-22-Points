import T22.RankWideData255
namespace T22.Labelled.Seal.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem wideRows255 : validStore wideWitness255.rows = true := by decide +kernel
end T22.Labelled.Seal.Marked
