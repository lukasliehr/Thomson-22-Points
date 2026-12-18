import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000

private theorem pairs20_21 : Kronecker.pairPass 20 21 = true := by decide +kernel

theorem pairs20 : ∀ j : Label, 20 < j → Kronecker.pairPass 20 j = true :=
  fun j e => by
    fin_cases j
    · exact ((by decide : ¬ (20 : Label) < 0) e).elim
    · exact ((by decide : ¬ (20 : Label) < 1) e).elim
    · exact ((by decide : ¬ (20 : Label) < 2) e).elim
    · exact ((by decide : ¬ (20 : Label) < 3) e).elim
    · exact ((by decide : ¬ (20 : Label) < 4) e).elim
    · exact ((by decide : ¬ (20 : Label) < 5) e).elim
    · exact ((by decide : ¬ (20 : Label) < 6) e).elim
    · exact ((by decide : ¬ (20 : Label) < 7) e).elim
    · exact ((by decide : ¬ (20 : Label) < 8) e).elim
    · exact ((by decide : ¬ (20 : Label) < 9) e).elim
    · exact ((by decide : ¬ (20 : Label) < 10) e).elim
    · exact ((by decide : ¬ (20 : Label) < 11) e).elim
    · exact ((by decide : ¬ (20 : Label) < 12) e).elim
    · exact ((by decide : ¬ (20 : Label) < 13) e).elim
    · exact ((by decide : ¬ (20 : Label) < 14) e).elim
    · exact ((by decide : ¬ (20 : Label) < 15) e).elim
    · exact ((by decide : ¬ (20 : Label) < 16) e).elim
    · exact ((by decide : ¬ (20 : Label) < 17) e).elim
    · exact ((by decide : ¬ (20 : Label) < 18) e).elim
    · exact ((by decide : ¬ (20 : Label) < 19) e).elim
    · exact ((by decide : ¬ (20 : Label) < 20) e).elim
    · exact pairs20_21

end T22.Labelled.Unordered
