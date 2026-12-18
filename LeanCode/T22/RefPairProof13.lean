import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs13_14 : Kronecker.pairPass 13 14 = true := by decide +kernel
private theorem pairs13_15 : Kronecker.pairPass 13 15 = true := by decide +kernel
private theorem pairs13_16 : Kronecker.pairPass 13 16 = true := by decide +kernel
private theorem pairs13_17 : Kronecker.pairPass 13 17 = true := by decide +kernel
private theorem pairs13_18 : Kronecker.pairPass 13 18 = true := by decide +kernel
private theorem pairs13_19 : Kronecker.pairPass 13 19 = true := by decide +kernel
private theorem pairs13_20 : Kronecker.pairPass 13 20 = true := by decide +kernel
private theorem pairs13_21 : Kronecker.pairPass 13 21 = true := by decide +kernel

theorem pairs13 : ∀ j : Label, 13 < j → Kronecker.pairPass 13 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (13 : Label) < 0) e).elim
    · exact ((by decide : ¬ (13 : Label) < 1) e).elim
    · exact ((by decide : ¬ (13 : Label) < 2) e).elim
    · exact ((by decide : ¬ (13 : Label) < 3) e).elim
    · exact ((by decide : ¬ (13 : Label) < 4) e).elim
    · exact ((by decide : ¬ (13 : Label) < 5) e).elim
    · exact ((by decide : ¬ (13 : Label) < 6) e).elim
    · exact ((by decide : ¬ (13 : Label) < 7) e).elim
    · exact ((by decide : ¬ (13 : Label) < 8) e).elim
    · exact ((by decide : ¬ (13 : Label) < 9) e).elim
    · exact ((by decide : ¬ (13 : Label) < 10) e).elim
    · exact ((by decide : ¬ (13 : Label) < 11) e).elim
    · exact ((by decide : ¬ (13 : Label) < 12) e).elim
    · exact ((by decide : ¬ (13 : Label) < 13) e).elim
    · exact pairs13_14
    · exact pairs13_15
    · exact pairs13_16
    · exact pairs13_17
    · exact pairs13_18
    · exact pairs13_19
    · exact pairs13_20
    · exact pairs13_21

end T22.Labelled.Unordered
