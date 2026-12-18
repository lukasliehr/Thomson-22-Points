import T22.RankSolidData
namespace T22.Labelled.Seal
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem solid_rows : validStore solid.rows = true := by decide +kernel
#print axioms solid_rows
end T22.Labelled.Seal
