import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs17_18 : Kronecker.pairPass 17 18 = true := by decide +kernel
private theorem pairs17_19 : Kronecker.pairPass 17 19 = true := by decide +kernel
private theorem pairs17_20 : Kronecker.pairPass 17 20 = true := by decide +kernel
private theorem pairs17_21 : Kronecker.pairPass 17 21 = true := by decide +kernel

theorem pairs17 : ∀ j : Label, 17 < j → Kronecker.pairPass 17 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (17 : Label) < 0) e).elim
    · exact ((by decide : ¬ (17 : Label) < 1) e).elim
    · exact ((by decide : ¬ (17 : Label) < 2) e).elim
    · exact ((by decide : ¬ (17 : Label) < 3) e).elim
    · exact ((by decide : ¬ (17 : Label) < 4) e).elim
    · exact ((by decide : ¬ (17 : Label) < 5) e).elim
    · exact ((by decide : ¬ (17 : Label) < 6) e).elim
    · exact ((by decide : ¬ (17 : Label) < 7) e).elim
    · exact ((by decide : ¬ (17 : Label) < 8) e).elim
    · exact ((by decide : ¬ (17 : Label) < 9) e).elim
    · exact ((by decide : ¬ (17 : Label) < 10) e).elim
    · exact ((by decide : ¬ (17 : Label) < 11) e).elim
    · exact ((by decide : ¬ (17 : Label) < 12) e).elim
    · exact ((by decide : ¬ (17 : Label) < 13) e).elim
    · exact ((by decide : ¬ (17 : Label) < 14) e).elim
    · exact ((by decide : ¬ (17 : Label) < 15) e).elim
    · exact ((by decide : ¬ (17 : Label) < 16) e).elim
    · exact ((by decide : ¬ (17 : Label) < 17) e).elim
    · exact pairs17_18
    · exact pairs17_19
    · exact pairs17_20
    · exact pairs17_21

end T22.Labelled.Unordered
