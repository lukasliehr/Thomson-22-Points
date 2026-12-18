import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs08_9 : Kronecker.pairPass 8 9 = true := by decide +kernel
private theorem pairs08_10 : Kronecker.pairPass 8 10 = true := by decide +kernel
private theorem pairs08_11 : Kronecker.pairPass 8 11 = true := by decide +kernel
private theorem pairs08_12 : Kronecker.pairPass 8 12 = true := by decide +kernel
private theorem pairs08_13 : Kronecker.pairPass 8 13 = true := by decide +kernel
private theorem pairs08_14 : Kronecker.pairPass 8 14 = true := by decide +kernel
private theorem pairs08_15 : Kronecker.pairPass 8 15 = true := by decide +kernel
private theorem pairs08_16 : Kronecker.pairPass 8 16 = true := by decide +kernel
private theorem pairs08_17 : Kronecker.pairPass 8 17 = true := by decide +kernel
private theorem pairs08_18 : Kronecker.pairPass 8 18 = true := by decide +kernel
private theorem pairs08_19 : Kronecker.pairPass 8 19 = true := by decide +kernel
private theorem pairs08_20 : Kronecker.pairPass 8 20 = true := by decide +kernel
private theorem pairs08_21 : Kronecker.pairPass 8 21 = true := by decide +kernel

theorem pairs08 : ∀ j : Label, 8 < j → Kronecker.pairPass 8 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (8 : Label) < 0) e).elim
    · exact ((by decide : ¬ (8 : Label) < 1) e).elim
    · exact ((by decide : ¬ (8 : Label) < 2) e).elim
    · exact ((by decide : ¬ (8 : Label) < 3) e).elim
    · exact ((by decide : ¬ (8 : Label) < 4) e).elim
    · exact ((by decide : ¬ (8 : Label) < 5) e).elim
    · exact ((by decide : ¬ (8 : Label) < 6) e).elim
    · exact ((by decide : ¬ (8 : Label) < 7) e).elim
    · exact ((by decide : ¬ (8 : Label) < 8) e).elim
    · exact pairs08_9
    · exact pairs08_10
    · exact pairs08_11
    · exact pairs08_12
    · exact pairs08_13
    · exact pairs08_14
    · exact pairs08_15
    · exact pairs08_16
    · exact pairs08_17
    · exact pairs08_18
    · exact pairs08_19
    · exact pairs08_20
    · exact pairs08_21

end T22.Labelled.Unordered
