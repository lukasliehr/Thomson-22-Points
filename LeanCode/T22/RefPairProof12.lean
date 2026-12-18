import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs12_13 : Kronecker.pairPass 12 13 = true := by decide +kernel
private theorem pairs12_14 : Kronecker.pairPass 12 14 = true := by decide +kernel
private theorem pairs12_15 : Kronecker.pairPass 12 15 = true := by decide +kernel
private theorem pairs12_16 : Kronecker.pairPass 12 16 = true := by decide +kernel
private theorem pairs12_17 : Kronecker.pairPass 12 17 = true := by decide +kernel
private theorem pairs12_18 : Kronecker.pairPass 12 18 = true := by decide +kernel
private theorem pairs12_19 : Kronecker.pairPass 12 19 = true := by decide +kernel
private theorem pairs12_20 : Kronecker.pairPass 12 20 = true := by decide +kernel
private theorem pairs12_21 : Kronecker.pairPass 12 21 = true := by decide +kernel

theorem pairs12 : ∀ j : Label, 12 < j → Kronecker.pairPass 12 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (12 : Label) < 0) e).elim
    · exact ((by decide : ¬ (12 : Label) < 1) e).elim
    · exact ((by decide : ¬ (12 : Label) < 2) e).elim
    · exact ((by decide : ¬ (12 : Label) < 3) e).elim
    · exact ((by decide : ¬ (12 : Label) < 4) e).elim
    · exact ((by decide : ¬ (12 : Label) < 5) e).elim
    · exact ((by decide : ¬ (12 : Label) < 6) e).elim
    · exact ((by decide : ¬ (12 : Label) < 7) e).elim
    · exact ((by decide : ¬ (12 : Label) < 8) e).elim
    · exact ((by decide : ¬ (12 : Label) < 9) e).elim
    · exact ((by decide : ¬ (12 : Label) < 10) e).elim
    · exact ((by decide : ¬ (12 : Label) < 11) e).elim
    · exact ((by decide : ¬ (12 : Label) < 12) e).elim
    · exact pairs12_13
    · exact pairs12_14
    · exact pairs12_15
    · exact pairs12_16
    · exact pairs12_17
    · exact pairs12_18
    · exact pairs12_19
    · exact pairs12_20
    · exact pairs12_21

end T22.Labelled.Unordered
