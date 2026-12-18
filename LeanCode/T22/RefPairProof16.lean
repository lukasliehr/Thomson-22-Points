import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs16_17 : Kronecker.pairPass 16 17 = true := by decide +kernel
private theorem pairs16_18 : Kronecker.pairPass 16 18 = true := by decide +kernel
private theorem pairs16_19 : Kronecker.pairPass 16 19 = true := by decide +kernel
private theorem pairs16_20 : Kronecker.pairPass 16 20 = true := by decide +kernel
private theorem pairs16_21 : Kronecker.pairPass 16 21 = true := by decide +kernel

theorem pairs16 : ∀ j : Label, 16 < j → Kronecker.pairPass 16 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (16 : Label) < 0) e).elim
    · exact ((by decide : ¬ (16 : Label) < 1) e).elim
    · exact ((by decide : ¬ (16 : Label) < 2) e).elim
    · exact ((by decide : ¬ (16 : Label) < 3) e).elim
    · exact ((by decide : ¬ (16 : Label) < 4) e).elim
    · exact ((by decide : ¬ (16 : Label) < 5) e).elim
    · exact ((by decide : ¬ (16 : Label) < 6) e).elim
    · exact ((by decide : ¬ (16 : Label) < 7) e).elim
    · exact ((by decide : ¬ (16 : Label) < 8) e).elim
    · exact ((by decide : ¬ (16 : Label) < 9) e).elim
    · exact ((by decide : ¬ (16 : Label) < 10) e).elim
    · exact ((by decide : ¬ (16 : Label) < 11) e).elim
    · exact ((by decide : ¬ (16 : Label) < 12) e).elim
    · exact ((by decide : ¬ (16 : Label) < 13) e).elim
    · exact ((by decide : ¬ (16 : Label) < 14) e).elim
    · exact ((by decide : ¬ (16 : Label) < 15) e).elim
    · exact ((by decide : ¬ (16 : Label) < 16) e).elim
    · exact pairs16_17
    · exact pairs16_18
    · exact pairs16_19
    · exact pairs16_20
    · exact pairs16_21

end T22.Labelled.Unordered
