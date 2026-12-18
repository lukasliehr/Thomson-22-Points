import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs07_8 : Kronecker.pairPass 7 8 = true := by decide +kernel
private theorem pairs07_9 : Kronecker.pairPass 7 9 = true := by decide +kernel
private theorem pairs07_10 : Kronecker.pairPass 7 10 = true := by decide +kernel
private theorem pairs07_11 : Kronecker.pairPass 7 11 = true := by decide +kernel
private theorem pairs07_12 : Kronecker.pairPass 7 12 = true := by decide +kernel
private theorem pairs07_13 : Kronecker.pairPass 7 13 = true := by decide +kernel
private theorem pairs07_14 : Kronecker.pairPass 7 14 = true := by decide +kernel
private theorem pairs07_15 : Kronecker.pairPass 7 15 = true := by decide +kernel
private theorem pairs07_16 : Kronecker.pairPass 7 16 = true := by decide +kernel
private theorem pairs07_17 : Kronecker.pairPass 7 17 = true := by decide +kernel
private theorem pairs07_18 : Kronecker.pairPass 7 18 = true := by decide +kernel
private theorem pairs07_19 : Kronecker.pairPass 7 19 = true := by decide +kernel
private theorem pairs07_20 : Kronecker.pairPass 7 20 = true := by decide +kernel
private theorem pairs07_21 : Kronecker.pairPass 7 21 = true := by decide +kernel

theorem pairs07 : ∀ j : Label, 7 < j → Kronecker.pairPass 7 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (7 : Label) < 0) e).elim
    · exact ((by decide : ¬ (7 : Label) < 1) e).elim
    · exact ((by decide : ¬ (7 : Label) < 2) e).elim
    · exact ((by decide : ¬ (7 : Label) < 3) e).elim
    · exact ((by decide : ¬ (7 : Label) < 4) e).elim
    · exact ((by decide : ¬ (7 : Label) < 5) e).elim
    · exact ((by decide : ¬ (7 : Label) < 6) e).elim
    · exact ((by decide : ¬ (7 : Label) < 7) e).elim
    · exact pairs07_8
    · exact pairs07_9
    · exact pairs07_10
    · exact pairs07_11
    · exact pairs07_12
    · exact pairs07_13
    · exact pairs07_14
    · exact pairs07_15
    · exact pairs07_16
    · exact pairs07_17
    · exact pairs07_18
    · exact pairs07_19
    · exact pairs07_20
    · exact pairs07_21

end T22.Labelled.Unordered
