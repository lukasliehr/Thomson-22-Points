import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs01_2 : Kronecker.pairPass 1 2 = true := by decide +kernel
private theorem pairs01_3 : Kronecker.pairPass 1 3 = true := by decide +kernel
private theorem pairs01_4 : Kronecker.pairPass 1 4 = true := by decide +kernel
private theorem pairs01_5 : Kronecker.pairPass 1 5 = true := by decide +kernel
private theorem pairs01_6 : Kronecker.pairPass 1 6 = true := by decide +kernel
private theorem pairs01_7 : Kronecker.pairPass 1 7 = true := by decide +kernel
private theorem pairs01_8 : Kronecker.pairPass 1 8 = true := by decide +kernel
private theorem pairs01_9 : Kronecker.pairPass 1 9 = true := by decide +kernel
private theorem pairs01_10 : Kronecker.pairPass 1 10 = true := by decide +kernel
private theorem pairs01_11 : Kronecker.pairPass 1 11 = true := by decide +kernel
private theorem pairs01_12 : Kronecker.pairPass 1 12 = true := by decide +kernel
private theorem pairs01_13 : Kronecker.pairPass 1 13 = true := by decide +kernel
private theorem pairs01_14 : Kronecker.pairPass 1 14 = true := by decide +kernel
private theorem pairs01_15 : Kronecker.pairPass 1 15 = true := by decide +kernel
private theorem pairs01_16 : Kronecker.pairPass 1 16 = true := by decide +kernel
private theorem pairs01_17 : Kronecker.pairPass 1 17 = true := by decide +kernel
private theorem pairs01_18 : Kronecker.pairPass 1 18 = true := by decide +kernel
private theorem pairs01_19 : Kronecker.pairPass 1 19 = true := by decide +kernel
private theorem pairs01_20 : Kronecker.pairPass 1 20 = true := by decide +kernel
private theorem pairs01_21 : Kronecker.pairPass 1 21 = true := by decide +kernel

theorem pairs01 : ∀ j : Label, 1 < j → Kronecker.pairPass 1 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (1 : Label) < 0) e).elim
    · exact ((by decide : ¬ (1 : Label) < 1) e).elim
    · exact pairs01_2
    · exact pairs01_3
    · exact pairs01_4
    · exact pairs01_5
    · exact pairs01_6
    · exact pairs01_7
    · exact pairs01_8
    · exact pairs01_9
    · exact pairs01_10
    · exact pairs01_11
    · exact pairs01_12
    · exact pairs01_13
    · exact pairs01_14
    · exact pairs01_15
    · exact pairs01_16
    · exact pairs01_17
    · exact pairs01_18
    · exact pairs01_19
    · exact pairs01_20
    · exact pairs01_21

end T22.Labelled.Unordered
