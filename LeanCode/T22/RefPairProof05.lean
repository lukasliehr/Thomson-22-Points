import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs05_6 : Kronecker.pairPass 5 6 = true := by decide +kernel
private theorem pairs05_7 : Kronecker.pairPass 5 7 = true := by decide +kernel
private theorem pairs05_8 : Kronecker.pairPass 5 8 = true := by decide +kernel
private theorem pairs05_9 : Kronecker.pairPass 5 9 = true := by decide +kernel
private theorem pairs05_10 : Kronecker.pairPass 5 10 = true := by decide +kernel
private theorem pairs05_11 : Kronecker.pairPass 5 11 = true := by decide +kernel
private theorem pairs05_12 : Kronecker.pairPass 5 12 = true := by decide +kernel
private theorem pairs05_13 : Kronecker.pairPass 5 13 = true := by decide +kernel
private theorem pairs05_14 : Kronecker.pairPass 5 14 = true := by decide +kernel
private theorem pairs05_15 : Kronecker.pairPass 5 15 = true := by decide +kernel
private theorem pairs05_16 : Kronecker.pairPass 5 16 = true := by decide +kernel
private theorem pairs05_17 : Kronecker.pairPass 5 17 = true := by decide +kernel
private theorem pairs05_18 : Kronecker.pairPass 5 18 = true := by decide +kernel
private theorem pairs05_19 : Kronecker.pairPass 5 19 = true := by decide +kernel
private theorem pairs05_20 : Kronecker.pairPass 5 20 = true := by decide +kernel
private theorem pairs05_21 : Kronecker.pairPass 5 21 = true := by decide +kernel

theorem pairs05 : ∀ j : Label, 5 < j → Kronecker.pairPass 5 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (5 : Label) < 0) e).elim
    · exact ((by decide : ¬ (5 : Label) < 1) e).elim
    · exact ((by decide : ¬ (5 : Label) < 2) e).elim
    · exact ((by decide : ¬ (5 : Label) < 3) e).elim
    · exact ((by decide : ¬ (5 : Label) < 4) e).elim
    · exact ((by decide : ¬ (5 : Label) < 5) e).elim
    · exact pairs05_6
    · exact pairs05_7
    · exact pairs05_8
    · exact pairs05_9
    · exact pairs05_10
    · exact pairs05_11
    · exact pairs05_12
    · exact pairs05_13
    · exact pairs05_14
    · exact pairs05_15
    · exact pairs05_16
    · exact pairs05_17
    · exact pairs05_18
    · exact pairs05_19
    · exact pairs05_20
    · exact pairs05_21

end T22.Labelled.Unordered
