import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs15_16 : Kronecker.pairPass 15 16 = true := by decide +kernel
private theorem pairs15_17 : Kronecker.pairPass 15 17 = true := by decide +kernel
private theorem pairs15_18 : Kronecker.pairPass 15 18 = true := by decide +kernel
private theorem pairs15_19 : Kronecker.pairPass 15 19 = true := by decide +kernel
private theorem pairs15_20 : Kronecker.pairPass 15 20 = true := by decide +kernel
private theorem pairs15_21 : Kronecker.pairPass 15 21 = true := by decide +kernel

theorem pairs15 : ∀ j : Label, 15 < j → Kronecker.pairPass 15 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (15 : Label) < 0) e).elim
    · exact ((by decide : ¬ (15 : Label) < 1) e).elim
    · exact ((by decide : ¬ (15 : Label) < 2) e).elim
    · exact ((by decide : ¬ (15 : Label) < 3) e).elim
    · exact ((by decide : ¬ (15 : Label) < 4) e).elim
    · exact ((by decide : ¬ (15 : Label) < 5) e).elim
    · exact ((by decide : ¬ (15 : Label) < 6) e).elim
    · exact ((by decide : ¬ (15 : Label) < 7) e).elim
    · exact ((by decide : ¬ (15 : Label) < 8) e).elim
    · exact ((by decide : ¬ (15 : Label) < 9) e).elim
    · exact ((by decide : ¬ (15 : Label) < 10) e).elim
    · exact ((by decide : ¬ (15 : Label) < 11) e).elim
    · exact ((by decide : ¬ (15 : Label) < 12) e).elim
    · exact ((by decide : ¬ (15 : Label) < 13) e).elim
    · exact ((by decide : ¬ (15 : Label) < 14) e).elim
    · exact ((by decide : ¬ (15 : Label) < 15) e).elim
    · exact pairs15_16
    · exact pairs15_17
    · exact pairs15_18
    · exact pairs15_19
    · exact pairs15_20
    · exact pairs15_21

end T22.Labelled.Unordered
