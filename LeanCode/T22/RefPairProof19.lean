import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs19_20 : Kronecker.pairPass 19 20 = true := by decide +kernel
private theorem pairs19_21 : Kronecker.pairPass 19 21 = true := by decide +kernel

theorem pairs19 : ∀ j : Label, 19 < j → Kronecker.pairPass 19 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (19 : Label) < 0) e).elim
    · exact ((by decide : ¬ (19 : Label) < 1) e).elim
    · exact ((by decide : ¬ (19 : Label) < 2) e).elim
    · exact ((by decide : ¬ (19 : Label) < 3) e).elim
    · exact ((by decide : ¬ (19 : Label) < 4) e).elim
    · exact ((by decide : ¬ (19 : Label) < 5) e).elim
    · exact ((by decide : ¬ (19 : Label) < 6) e).elim
    · exact ((by decide : ¬ (19 : Label) < 7) e).elim
    · exact ((by decide : ¬ (19 : Label) < 8) e).elim
    · exact ((by decide : ¬ (19 : Label) < 9) e).elim
    · exact ((by decide : ¬ (19 : Label) < 10) e).elim
    · exact ((by decide : ¬ (19 : Label) < 11) e).elim
    · exact ((by decide : ¬ (19 : Label) < 12) e).elim
    · exact ((by decide : ¬ (19 : Label) < 13) e).elim
    · exact ((by decide : ¬ (19 : Label) < 14) e).elim
    · exact ((by decide : ¬ (19 : Label) < 15) e).elim
    · exact ((by decide : ¬ (19 : Label) < 16) e).elim
    · exact ((by decide : ¬ (19 : Label) < 17) e).elim
    · exact ((by decide : ¬ (19 : Label) < 18) e).elim
    · exact ((by decide : ¬ (19 : Label) < 19) e).elim
    · exact pairs19_20
    · exact pairs19_21

end T22.Labelled.Unordered
