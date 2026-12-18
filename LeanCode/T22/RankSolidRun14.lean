import T22.RankSolidCheck
import T22.RankSolidData

namespace T22.Labelled.Seal
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem cell14_15_16 : solid.solidTest 14 15 16 = true := by decide +kernel
private theorem cell14_15_17 : solid.solidTest 14 15 17 = true := by decide +kernel
private theorem cell14_15_18 : solid.solidTest 14 15 18 = true := by decide +kernel
private theorem cell14_15_19 : solid.solidTest 14 15 19 = true := by decide +kernel
private theorem cell14_15_20 : solid.solidTest 14 15 20 = true := by decide +kernel
private theorem cell14_15_21 : solid.solidTest 14 15 21 = true := by decide +kernel
private theorem pair14_15 : stage3 solid 14 15 := ⟨cell14_15_16,cell14_15_17,cell14_15_18,cell14_15_19,cell14_15_20,cell14_15_21,trivial⟩
private theorem cell14_16_17 : solid.solidTest 14 16 17 = true := by decide +kernel
private theorem cell14_16_18 : solid.solidTest 14 16 18 = true := by decide +kernel
private theorem cell14_16_19 : solid.solidTest 14 16 19 = true := by decide +kernel
private theorem cell14_16_20 : solid.solidTest 14 16 20 = true := by decide +kernel
private theorem cell14_16_21 : solid.solidTest 14 16 21 = true := by decide +kernel
private theorem pair14_16 : stage3 solid 14 16 := ⟨cell14_16_17,cell14_16_18,cell14_16_19,cell14_16_20,cell14_16_21,trivial⟩
private theorem cell14_17_18 : solid.solidTest 14 17 18 = true := by decide +kernel
private theorem cell14_17_19 : solid.solidTest 14 17 19 = true := by decide +kernel
private theorem cell14_17_20 : solid.solidTest 14 17 20 = true := by decide +kernel
private theorem cell14_17_21 : solid.solidTest 14 17 21 = true := by decide +kernel
private theorem pair14_17 : stage3 solid 14 17 := ⟨cell14_17_18,cell14_17_19,cell14_17_20,cell14_17_21,trivial⟩
private theorem cell14_18_19 : solid.solidTest 14 18 19 = true := by decide +kernel
private theorem cell14_18_20 : solid.solidTest 14 18 20 = true := by decide +kernel
private theorem cell14_18_21 : solid.solidTest 14 18 21 = true := by decide +kernel
private theorem pair14_18 : stage3 solid 14 18 := ⟨cell14_18_19,cell14_18_20,cell14_18_21,trivial⟩
private theorem cell14_19_20 : solid.solidTest 14 19 20 = true := by decide +kernel
private theorem cell14_19_21 : solid.solidTest 14 19 21 = true := by decide +kernel
private theorem pair14_19 : stage3 solid 14 19 := ⟨cell14_19_20,cell14_19_21,trivial⟩
private theorem cell14_20_21 : solid.solidTest 14 20 21 = true := by decide +kernel
private theorem pair14_20 : stage3 solid 14 20 := ⟨cell14_20_21,trivial⟩
theorem stageSolid14 : stage2 solid 14 := ⟨pair14_15,pair14_16,pair14_17,pair14_18,pair14_19,pair14_20,trivial⟩
private theorem cell15_16_17 : solid.solidTest 15 16 17 = true := by decide +kernel
private theorem cell15_16_18 : solid.solidTest 15 16 18 = true := by decide +kernel
private theorem cell15_16_19 : solid.solidTest 15 16 19 = true := by decide +kernel
private theorem cell15_16_20 : solid.solidTest 15 16 20 = true := by decide +kernel
private theorem cell15_16_21 : solid.solidTest 15 16 21 = true := by decide +kernel
private theorem pair15_16 : stage3 solid 15 16 := ⟨cell15_16_17,cell15_16_18,cell15_16_19,cell15_16_20,cell15_16_21,trivial⟩
private theorem cell15_17_18 : solid.solidTest 15 17 18 = true := by decide +kernel
private theorem cell15_17_19 : solid.solidTest 15 17 19 = true := by decide +kernel
private theorem cell15_17_20 : solid.solidTest 15 17 20 = true := by decide +kernel
private theorem cell15_17_21 : solid.solidTest 15 17 21 = true := by decide +kernel
private theorem pair15_17 : stage3 solid 15 17 := ⟨cell15_17_18,cell15_17_19,cell15_17_20,cell15_17_21,trivial⟩
private theorem cell15_18_19 : solid.solidTest 15 18 19 = true := by decide +kernel
private theorem cell15_18_20 : solid.solidTest 15 18 20 = true := by decide +kernel
private theorem cell15_18_21 : solid.solidTest 15 18 21 = true := by decide +kernel
private theorem pair15_18 : stage3 solid 15 18 := ⟨cell15_18_19,cell15_18_20,cell15_18_21,trivial⟩
private theorem cell15_19_20 : solid.solidTest 15 19 20 = true := by decide +kernel
private theorem cell15_19_21 : solid.solidTest 15 19 21 = true := by decide +kernel
private theorem pair15_19 : stage3 solid 15 19 := ⟨cell15_19_20,cell15_19_21,trivial⟩
private theorem cell15_20_21 : solid.solidTest 15 20 21 = true := by decide +kernel
private theorem pair15_20 : stage3 solid 15 20 := ⟨cell15_20_21,trivial⟩
theorem stageSolid15 : stage2 solid 15 := ⟨pair15_16,pair15_17,pair15_18,pair15_19,pair15_20,trivial⟩
private theorem cell16_17_18 : solid.solidTest 16 17 18 = true := by decide +kernel
private theorem cell16_17_19 : solid.solidTest 16 17 19 = true := by decide +kernel
private theorem cell16_17_20 : solid.solidTest 16 17 20 = true := by decide +kernel
private theorem cell16_17_21 : solid.solidTest 16 17 21 = true := by decide +kernel
private theorem pair16_17 : stage3 solid 16 17 := ⟨cell16_17_18,cell16_17_19,cell16_17_20,cell16_17_21,trivial⟩
private theorem cell16_18_19 : solid.solidTest 16 18 19 = true := by decide +kernel
private theorem cell16_18_20 : solid.solidTest 16 18 20 = true := by decide +kernel
private theorem cell16_18_21 : solid.solidTest 16 18 21 = true := by decide +kernel
private theorem pair16_18 : stage3 solid 16 18 := ⟨cell16_18_19,cell16_18_20,cell16_18_21,trivial⟩
private theorem cell16_19_20 : solid.solidTest 16 19 20 = true := by decide +kernel
private theorem cell16_19_21 : solid.solidTest 16 19 21 = true := by decide +kernel
private theorem pair16_19 : stage3 solid 16 19 := ⟨cell16_19_20,cell16_19_21,trivial⟩
private theorem cell16_20_21 : solid.solidTest 16 20 21 = true := by decide +kernel
private theorem pair16_20 : stage3 solid 16 20 := ⟨cell16_20_21,trivial⟩
theorem stageSolid16 : stage2 solid 16 := ⟨pair16_17,pair16_18,pair16_19,pair16_20,trivial⟩
private theorem cell17_18_19 : solid.solidTest 17 18 19 = true := by decide +kernel
private theorem cell17_18_20 : solid.solidTest 17 18 20 = true := by decide +kernel
private theorem cell17_18_21 : solid.solidTest 17 18 21 = true := by decide +kernel
private theorem pair17_18 : stage3 solid 17 18 := ⟨cell17_18_19,cell17_18_20,cell17_18_21,trivial⟩
private theorem cell17_19_20 : solid.solidTest 17 19 20 = true := by decide +kernel
private theorem cell17_19_21 : solid.solidTest 17 19 21 = true := by decide +kernel
private theorem pair17_19 : stage3 solid 17 19 := ⟨cell17_19_20,cell17_19_21,trivial⟩
private theorem cell17_20_21 : solid.solidTest 17 20 21 = true := by decide +kernel
private theorem pair17_20 : stage3 solid 17 20 := ⟨cell17_20_21,trivial⟩
theorem stageSolid17 : stage2 solid 17 := ⟨pair17_18,pair17_19,pair17_20,trivial⟩
private theorem cell18_19_20 : solid.solidTest 18 19 20 = true := by decide +kernel
private theorem cell18_19_21 : solid.solidTest 18 19 21 = true := by decide +kernel
private theorem pair18_19 : stage3 solid 18 19 := ⟨cell18_19_20,cell18_19_21,trivial⟩
private theorem cell18_20_21 : solid.solidTest 18 20 21 = true := by decide +kernel
private theorem pair18_20 : stage3 solid 18 20 := ⟨cell18_20_21,trivial⟩
theorem stageSolid18 : stage2 solid 18 := ⟨pair18_19,pair18_20,trivial⟩
private theorem cell19_20_21 : solid.solidTest 19 20 21 = true := by decide +kernel
private theorem pair19_20 : stage3 solid 19 20 := ⟨cell19_20_21,trivial⟩
theorem stageSolid19 : stage2 solid 19 := ⟨pair19_20,trivial⟩
end T22.Labelled.Seal
