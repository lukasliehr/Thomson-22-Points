import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs02_3 : Kronecker.pairPass 2 3 = true := by decide +kernel
private theorem pairs02_4 : Kronecker.pairPass 2 4 = true := by decide +kernel
private theorem pairs02_5 : Kronecker.pairPass 2 5 = true := by decide +kernel
private theorem pairs02_6 : Kronecker.pairPass 2 6 = true := by decide +kernel
private theorem pairs02_7 : Kronecker.pairPass 2 7 = true := by decide +kernel
private theorem pairs02_8 : Kronecker.pairPass 2 8 = true := by decide +kernel
private theorem pairs02_9 : Kronecker.pairPass 2 9 = true := by decide +kernel
private theorem pairs02_10 : Kronecker.pairPass 2 10 = true := by decide +kernel
private theorem pairs02_11 : Kronecker.pairPass 2 11 = true := by decide +kernel
private theorem pairs02_12 : Kronecker.pairPass 2 12 = true := by decide +kernel
private theorem pairs02_13 : Kronecker.pairPass 2 13 = true := by decide +kernel
private theorem pairs02_14 : Kronecker.pairPass 2 14 = true := by decide +kernel
private theorem pairs02_15 : Kronecker.pairPass 2 15 = true := by decide +kernel
private theorem pairs02_16 : Kronecker.pairPass 2 16 = true := by decide +kernel
private theorem pairs02_17 : Kronecker.pairPass 2 17 = true := by decide +kernel
private theorem pairs02_18 : Kronecker.pairPass 2 18 = true := by decide +kernel
private theorem pairs02_19 : Kronecker.pairPass 2 19 = true := by decide +kernel
private theorem pairs02_20 : Kronecker.pairPass 2 20 = true := by decide +kernel
private theorem pairs02_21 : Kronecker.pairPass 2 21 = true := by decide +kernel

theorem pairs02 : ∀ j : Label, 2 < j → Kronecker.pairPass 2 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (2 : Label) < 0) e).elim
    · exact ((by decide : ¬ (2 : Label) < 1) e).elim
    · exact ((by decide : ¬ (2 : Label) < 2) e).elim
    · exact pairs02_3
    · exact pairs02_4
    · exact pairs02_5
    · exact pairs02_6
    · exact pairs02_7
    · exact pairs02_8
    · exact pairs02_9
    · exact pairs02_10
    · exact pairs02_11
    · exact pairs02_12
    · exact pairs02_13
    · exact pairs02_14
    · exact pairs02_15
    · exact pairs02_16
    · exact pairs02_17
    · exact pairs02_18
    · exact pairs02_19
    · exact pairs02_20
    · exact pairs02_21

end T22.Labelled.Unordered
