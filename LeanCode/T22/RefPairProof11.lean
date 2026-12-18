import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs11_12 : Kronecker.pairPass 11 12 = true := by decide +kernel
private theorem pairs11_13 : Kronecker.pairPass 11 13 = true := by decide +kernel
private theorem pairs11_14 : Kronecker.pairPass 11 14 = true := by decide +kernel
private theorem pairs11_15 : Kronecker.pairPass 11 15 = true := by decide +kernel
private theorem pairs11_16 : Kronecker.pairPass 11 16 = true := by decide +kernel
private theorem pairs11_17 : Kronecker.pairPass 11 17 = true := by decide +kernel
private theorem pairs11_18 : Kronecker.pairPass 11 18 = true := by decide +kernel
private theorem pairs11_19 : Kronecker.pairPass 11 19 = true := by decide +kernel
private theorem pairs11_20 : Kronecker.pairPass 11 20 = true := by decide +kernel
private theorem pairs11_21 : Kronecker.pairPass 11 21 = true := by decide +kernel

theorem pairs11 : ∀ j : Label, 11 < j → Kronecker.pairPass 11 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (11 : Label) < 0) e).elim
    · exact ((by decide : ¬ (11 : Label) < 1) e).elim
    · exact ((by decide : ¬ (11 : Label) < 2) e).elim
    · exact ((by decide : ¬ (11 : Label) < 3) e).elim
    · exact ((by decide : ¬ (11 : Label) < 4) e).elim
    · exact ((by decide : ¬ (11 : Label) < 5) e).elim
    · exact ((by decide : ¬ (11 : Label) < 6) e).elim
    · exact ((by decide : ¬ (11 : Label) < 7) e).elim
    · exact ((by decide : ¬ (11 : Label) < 8) e).elim
    · exact ((by decide : ¬ (11 : Label) < 9) e).elim
    · exact ((by decide : ¬ (11 : Label) < 10) e).elim
    · exact ((by decide : ¬ (11 : Label) < 11) e).elim
    · exact pairs11_12
    · exact pairs11_13
    · exact pairs11_14
    · exact pairs11_15
    · exact pairs11_16
    · exact pairs11_17
    · exact pairs11_18
    · exact pairs11_19
    · exact pairs11_20
    · exact pairs11_21

end T22.Labelled.Unordered
