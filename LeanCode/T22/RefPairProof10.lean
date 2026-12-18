import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs10_11 : Kronecker.pairPass 10 11 = true := by decide +kernel
private theorem pairs10_12 : Kronecker.pairPass 10 12 = true := by decide +kernel
private theorem pairs10_13 : Kronecker.pairPass 10 13 = true := by decide +kernel
private theorem pairs10_14 : Kronecker.pairPass 10 14 = true := by decide +kernel
private theorem pairs10_15 : Kronecker.pairPass 10 15 = true := by decide +kernel
private theorem pairs10_16 : Kronecker.pairPass 10 16 = true := by decide +kernel
private theorem pairs10_17 : Kronecker.pairPass 10 17 = true := by decide +kernel
private theorem pairs10_18 : Kronecker.pairPass 10 18 = true := by decide +kernel
private theorem pairs10_19 : Kronecker.pairPass 10 19 = true := by decide +kernel
private theorem pairs10_20 : Kronecker.pairPass 10 20 = true := by decide +kernel
private theorem pairs10_21 : Kronecker.pairPass 10 21 = true := by decide +kernel

theorem pairs10 : ∀ j : Label, 10 < j → Kronecker.pairPass 10 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (10 : Label) < 0) e).elim
    · exact ((by decide : ¬ (10 : Label) < 1) e).elim
    · exact ((by decide : ¬ (10 : Label) < 2) e).elim
    · exact ((by decide : ¬ (10 : Label) < 3) e).elim
    · exact ((by decide : ¬ (10 : Label) < 4) e).elim
    · exact ((by decide : ¬ (10 : Label) < 5) e).elim
    · exact ((by decide : ¬ (10 : Label) < 6) e).elim
    · exact ((by decide : ¬ (10 : Label) < 7) e).elim
    · exact ((by decide : ¬ (10 : Label) < 8) e).elim
    · exact ((by decide : ¬ (10 : Label) < 9) e).elim
    · exact ((by decide : ¬ (10 : Label) < 10) e).elim
    · exact pairs10_11
    · exact pairs10_12
    · exact pairs10_13
    · exact pairs10_14
    · exact pairs10_15
    · exact pairs10_16
    · exact pairs10_17
    · exact pairs10_18
    · exact pairs10_19
    · exact pairs10_20
    · exact pairs10_21

end T22.Labelled.Unordered
