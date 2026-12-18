import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs03_4 : Kronecker.pairPass 3 4 = true := by decide +kernel
private theorem pairs03_5 : Kronecker.pairPass 3 5 = true := by decide +kernel
private theorem pairs03_6 : Kronecker.pairPass 3 6 = true := by decide +kernel
private theorem pairs03_7 : Kronecker.pairPass 3 7 = true := by decide +kernel
private theorem pairs03_8 : Kronecker.pairPass 3 8 = true := by decide +kernel
private theorem pairs03_9 : Kronecker.pairPass 3 9 = true := by decide +kernel
private theorem pairs03_10 : Kronecker.pairPass 3 10 = true := by decide +kernel
private theorem pairs03_11 : Kronecker.pairPass 3 11 = true := by decide +kernel
private theorem pairs03_12 : Kronecker.pairPass 3 12 = true := by decide +kernel
private theorem pairs03_13 : Kronecker.pairPass 3 13 = true := by decide +kernel
private theorem pairs03_14 : Kronecker.pairPass 3 14 = true := by decide +kernel
private theorem pairs03_15 : Kronecker.pairPass 3 15 = true := by decide +kernel
private theorem pairs03_16 : Kronecker.pairPass 3 16 = true := by decide +kernel
private theorem pairs03_17 : Kronecker.pairPass 3 17 = true := by decide +kernel
private theorem pairs03_18 : Kronecker.pairPass 3 18 = true := by decide +kernel
private theorem pairs03_19 : Kronecker.pairPass 3 19 = true := by decide +kernel
private theorem pairs03_20 : Kronecker.pairPass 3 20 = true := by decide +kernel
private theorem pairs03_21 : Kronecker.pairPass 3 21 = true := by decide +kernel

theorem pairs03 : ∀ j : Label, 3 < j → Kronecker.pairPass 3 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (3 : Label) < 0) e).elim
    · exact ((by decide : ¬ (3 : Label) < 1) e).elim
    · exact ((by decide : ¬ (3 : Label) < 2) e).elim
    · exact ((by decide : ¬ (3 : Label) < 3) e).elim
    · exact pairs03_4
    · exact pairs03_5
    · exact pairs03_6
    · exact pairs03_7
    · exact pairs03_8
    · exact pairs03_9
    · exact pairs03_10
    · exact pairs03_11
    · exact pairs03_12
    · exact pairs03_13
    · exact pairs03_14
    · exact pairs03_15
    · exact pairs03_16
    · exact pairs03_17
    · exact pairs03_18
    · exact pairs03_19
    · exact pairs03_20
    · exact pairs03_21

end T22.Labelled.Unordered
