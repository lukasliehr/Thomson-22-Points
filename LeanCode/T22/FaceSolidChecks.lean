import T22.FaceSolidData
import T22.RankSolidData

namespace T22.Labelled.Seal.Solid
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000
set_option Elab.async false

private theorem row0 : ∀ j : Label, 0 < j → ledger.checked solid 0 j = true := by
  decide +kernel

private theorem row1 : ∀ j : Label, 1 < j → ledger.checked solid 1 j = true := by
  decide +kernel

private theorem row2 : ∀ j : Label, 2 < j → ledger.checked solid 2 j = true := by
  decide +kernel

private theorem row3 : ∀ j : Label, 3 < j → ledger.checked solid 3 j = true := by
  decide +kernel

private theorem row4 : ∀ j : Label, 4 < j → ledger.checked solid 4 j = true := by
  decide +kernel

private theorem row5 : ∀ j : Label, 5 < j → ledger.checked solid 5 j = true := by
  decide +kernel

private theorem row6 : ∀ j : Label, 6 < j → ledger.checked solid 6 j = true := by
  decide +kernel

private theorem row7 : ∀ j : Label, 7 < j → ledger.checked solid 7 j = true := by
  decide +kernel

private theorem row8 : ∀ j : Label, 8 < j → ledger.checked solid 8 j = true := by
  decide +kernel

private theorem row9 : ∀ j : Label, 9 < j → ledger.checked solid 9 j = true := by
  decide +kernel

private theorem row10 : ∀ j : Label, 10 < j → ledger.checked solid 10 j = true := by
  decide +kernel

private theorem row11 : ∀ j : Label, 11 < j → ledger.checked solid 11 j = true := by
  decide +kernel

private theorem row12 : ∀ j : Label, 12 < j → ledger.checked solid 12 j = true := by
  decide +kernel

private theorem row13 : ∀ j : Label, 13 < j → ledger.checked solid 13 j = true := by
  decide +kernel

private theorem row14 : ∀ j : Label, 14 < j → ledger.checked solid 14 j = true := by
  decide +kernel

private theorem row15 : ∀ j : Label, 15 < j → ledger.checked solid 15 j = true := by
  decide +kernel

private theorem row16 : ∀ j : Label, 16 < j → ledger.checked solid 16 j = true := by
  decide +kernel

private theorem row17 : ∀ j : Label, 17 < j → ledger.checked solid 17 j = true := by
  decide +kernel

private theorem row18 : ∀ j : Label, 18 < j → ledger.checked solid 18 j = true := by
  decide +kernel

private theorem row19 : ∀ j : Label, 19 < j → ledger.checked solid 19 j = true := by
  decide +kernel

private theorem row20 : ∀ j : Label, 20 < j → ledger.checked solid 20 j = true := by
  decide +kernel

theorem solid_pairs : ∀ i j : Label, i < j → ledger.checked solid i j = true :=
  fun i j h => by
    fin_cases i
    · exact row0 j h
    · exact row1 j h
    · exact row2 j h
    · exact row3 j h
    · exact row4 j h
    · exact row5 j h
    · exact row6 j h
    · exact row7 j h
    · exact row8 j h
    · exact row9 j h
    · exact row10 j h
    · exact row11 j h
    · exact row12 j h
    · exact row13 j h
    · exact row14 j h
    · exact row15 j h
    · exact row16 j h
    · exact row17 j h
    · exact row18 j h
    · exact row19 j h
    · exact row20 j h
    · exact (not_lt_of_ge (Fin.le_last _) h).elim
end T22.Labelled.Seal.Solid
#print axioms T22.Labelled.Seal.Solid.solid_pairs
