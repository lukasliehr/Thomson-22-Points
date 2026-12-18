import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs04_5 : Kronecker.pairPass 4 5 = true := by decide +kernel
private theorem pairs04_6 : Kronecker.pairPass 4 6 = true := by decide +kernel
private theorem pairs04_7 : Kronecker.pairPass 4 7 = true := by decide +kernel
private theorem pairs04_8 : Kronecker.pairPass 4 8 = true := by decide +kernel
private theorem pairs04_9 : Kronecker.pairPass 4 9 = true := by decide +kernel
private theorem pairs04_10 : Kronecker.pairPass 4 10 = true := by decide +kernel
private theorem pairs04_11 : Kronecker.pairPass 4 11 = true := by decide +kernel
private theorem pairs04_12 : Kronecker.pairPass 4 12 = true := by decide +kernel
private theorem pairs04_13 : Kronecker.pairPass 4 13 = true := by decide +kernel
private theorem pairs04_14 : Kronecker.pairPass 4 14 = true := by decide +kernel
private theorem pairs04_15 : Kronecker.pairPass 4 15 = true := by decide +kernel
private theorem pairs04_16 : Kronecker.pairPass 4 16 = true := by decide +kernel
private theorem pairs04_17 : Kronecker.pairPass 4 17 = true := by decide +kernel
private theorem pairs04_18 : Kronecker.pairPass 4 18 = true := by decide +kernel
private theorem pairs04_19 : Kronecker.pairPass 4 19 = true := by decide +kernel
private theorem pairs04_20 : Kronecker.pairPass 4 20 = true := by decide +kernel
private theorem pairs04_21 : Kronecker.pairPass 4 21 = true := by decide +kernel

theorem pairs04 : ∀ j : Label, 4 < j → Kronecker.pairPass 4 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (4 : Label) < 0) e).elim
    · exact ((by decide : ¬ (4 : Label) < 1) e).elim
    · exact ((by decide : ¬ (4 : Label) < 2) e).elim
    · exact ((by decide : ¬ (4 : Label) < 3) e).elim
    · exact ((by decide : ¬ (4 : Label) < 4) e).elim
    · exact pairs04_5
    · exact pairs04_6
    · exact pairs04_7
    · exact pairs04_8
    · exact pairs04_9
    · exact pairs04_10
    · exact pairs04_11
    · exact pairs04_12
    · exact pairs04_13
    · exact pairs04_14
    · exact pairs04_15
    · exact pairs04_16
    · exact pairs04_17
    · exact pairs04_18
    · exact pairs04_19
    · exact pairs04_20
    · exact pairs04_21

end T22.Labelled.Unordered
