import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs09_10 : Kronecker.pairPass 9 10 = true := by decide +kernel
private theorem pairs09_11 : Kronecker.pairPass 9 11 = true := by decide +kernel
private theorem pairs09_12 : Kronecker.pairPass 9 12 = true := by decide +kernel
private theorem pairs09_13 : Kronecker.pairPass 9 13 = true := by decide +kernel
private theorem pairs09_14 : Kronecker.pairPass 9 14 = true := by decide +kernel
private theorem pairs09_15 : Kronecker.pairPass 9 15 = true := by decide +kernel
private theorem pairs09_16 : Kronecker.pairPass 9 16 = true := by decide +kernel
private theorem pairs09_17 : Kronecker.pairPass 9 17 = true := by decide +kernel
private theorem pairs09_18 : Kronecker.pairPass 9 18 = true := by decide +kernel
private theorem pairs09_19 : Kronecker.pairPass 9 19 = true := by decide +kernel
private theorem pairs09_20 : Kronecker.pairPass 9 20 = true := by decide +kernel
private theorem pairs09_21 : Kronecker.pairPass 9 21 = true := by decide +kernel

theorem pairs09 : ∀ j : Label, 9 < j → Kronecker.pairPass 9 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (9 : Label) < 0) e).elim
    · exact ((by decide : ¬ (9 : Label) < 1) e).elim
    · exact ((by decide : ¬ (9 : Label) < 2) e).elim
    · exact ((by decide : ¬ (9 : Label) < 3) e).elim
    · exact ((by decide : ¬ (9 : Label) < 4) e).elim
    · exact ((by decide : ¬ (9 : Label) < 5) e).elim
    · exact ((by decide : ¬ (9 : Label) < 6) e).elim
    · exact ((by decide : ¬ (9 : Label) < 7) e).elim
    · exact ((by decide : ¬ (9 : Label) < 8) e).elim
    · exact ((by decide : ¬ (9 : Label) < 9) e).elim
    · exact pairs09_10
    · exact pairs09_11
    · exact pairs09_12
    · exact pairs09_13
    · exact pairs09_14
    · exact pairs09_15
    · exact pairs09_16
    · exact pairs09_17
    · exact pairs09_18
    · exact pairs09_19
    · exact pairs09_20
    · exact pairs09_21

end T22.Labelled.Unordered
