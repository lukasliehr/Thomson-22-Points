import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs06_7 : Kronecker.pairPass 6 7 = true := by decide +kernel
private theorem pairs06_8 : Kronecker.pairPass 6 8 = true := by decide +kernel
private theorem pairs06_9 : Kronecker.pairPass 6 9 = true := by decide +kernel
private theorem pairs06_10 : Kronecker.pairPass 6 10 = true := by decide +kernel
private theorem pairs06_11 : Kronecker.pairPass 6 11 = true := by decide +kernel
private theorem pairs06_12 : Kronecker.pairPass 6 12 = true := by decide +kernel
private theorem pairs06_13 : Kronecker.pairPass 6 13 = true := by decide +kernel
private theorem pairs06_14 : Kronecker.pairPass 6 14 = true := by decide +kernel
private theorem pairs06_15 : Kronecker.pairPass 6 15 = true := by decide +kernel
private theorem pairs06_16 : Kronecker.pairPass 6 16 = true := by decide +kernel
private theorem pairs06_17 : Kronecker.pairPass 6 17 = true := by decide +kernel
private theorem pairs06_18 : Kronecker.pairPass 6 18 = true := by decide +kernel
private theorem pairs06_19 : Kronecker.pairPass 6 19 = true := by decide +kernel
private theorem pairs06_20 : Kronecker.pairPass 6 20 = true := by decide +kernel
private theorem pairs06_21 : Kronecker.pairPass 6 21 = true := by decide +kernel

theorem pairs06 : ∀ j : Label, 6 < j → Kronecker.pairPass 6 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (6 : Label) < 0) e).elim
    · exact ((by decide : ¬ (6 : Label) < 1) e).elim
    · exact ((by decide : ¬ (6 : Label) < 2) e).elim
    · exact ((by decide : ¬ (6 : Label) < 3) e).elim
    · exact ((by decide : ¬ (6 : Label) < 4) e).elim
    · exact ((by decide : ¬ (6 : Label) < 5) e).elim
    · exact ((by decide : ¬ (6 : Label) < 6) e).elim
    · exact pairs06_7
    · exact pairs06_8
    · exact pairs06_9
    · exact pairs06_10
    · exact pairs06_11
    · exact pairs06_12
    · exact pairs06_13
    · exact pairs06_14
    · exact pairs06_15
    · exact pairs06_16
    · exact pairs06_17
    · exact pairs06_18
    · exact pairs06_19
    · exact pairs06_20
    · exact pairs06_21

end T22.Labelled.Unordered
