import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs14_15 : Kronecker.pairPass 14 15 = true := by decide +kernel
private theorem pairs14_16 : Kronecker.pairPass 14 16 = true := by decide +kernel
private theorem pairs14_17 : Kronecker.pairPass 14 17 = true := by decide +kernel
private theorem pairs14_18 : Kronecker.pairPass 14 18 = true := by decide +kernel
private theorem pairs14_19 : Kronecker.pairPass 14 19 = true := by decide +kernel
private theorem pairs14_20 : Kronecker.pairPass 14 20 = true := by decide +kernel
private theorem pairs14_21 : Kronecker.pairPass 14 21 = true := by decide +kernel

theorem pairs14 : ∀ j : Label, 14 < j → Kronecker.pairPass 14 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (14 : Label) < 0) e).elim
    · exact ((by decide : ¬ (14 : Label) < 1) e).elim
    · exact ((by decide : ¬ (14 : Label) < 2) e).elim
    · exact ((by decide : ¬ (14 : Label) < 3) e).elim
    · exact ((by decide : ¬ (14 : Label) < 4) e).elim
    · exact ((by decide : ¬ (14 : Label) < 5) e).elim
    · exact ((by decide : ¬ (14 : Label) < 6) e).elim
    · exact ((by decide : ¬ (14 : Label) < 7) e).elim
    · exact ((by decide : ¬ (14 : Label) < 8) e).elim
    · exact ((by decide : ¬ (14 : Label) < 9) e).elim
    · exact ((by decide : ¬ (14 : Label) < 10) e).elim
    · exact ((by decide : ¬ (14 : Label) < 11) e).elim
    · exact ((by decide : ¬ (14 : Label) < 12) e).elim
    · exact ((by decide : ¬ (14 : Label) < 13) e).elim
    · exact ((by decide : ¬ (14 : Label) < 14) e).elim
    · exact pairs14_15
    · exact pairs14_16
    · exact pairs14_17
    · exact pairs14_18
    · exact pairs14_19
    · exact pairs14_20
    · exact pairs14_21

end T22.Labelled.Unordered
