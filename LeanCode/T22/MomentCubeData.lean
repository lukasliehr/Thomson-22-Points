import T22.MomentCubeAxis0
import T22.MomentCubeAxis1
import T22.MomentCubeAxis2

noncomputable section
namespace T22.Moment.Cube
noncomputable def bank : Fin 3 → ℕ → Tile
  | 0, 0 => b0_0
  | 0, 1 => b0_1
  | 0, 2 => b0_2
  | 0, 3 => b0_3
  | 0, 4 => b0_4
  | 0, 5 => b0_5
  | 0, 6 => b0_6
  | 0, 7 => b0_7
  | 0, 8 => b0_8
  | 0, 9 => b0_9
  | 0, 10 => b0_10
  | 0, 11 => b0_11
  | 1, 0 => b1_0
  | 1, 1 => b1_1
  | 1, 2 => b1_2
  | 1, 3 => b1_3
  | 1, 4 => b1_4
  | 1, 5 => b1_5
  | 1, 6 => b1_6
  | 1, 7 => b1_7
  | 1, 8 => b1_8
  | 1, 9 => b1_9
  | 1, 10 => b1_10
  | 1, 11 => b1_11
  | 2, 0 => b2_0
  | 2, 1 => b2_1
  | 2, 2 => b2_2
  | 2, 3 => b2_3
  | 2, 4 => b2_4
  | 2, 5 => b2_5
  | 2, 6 => b2_6
  | 2, 7 => b2_7
  | 2, 8 => b2_8
  | 2, 9 => b2_9
  | 2, 10 => b2_10
  | 2, 11 => b2_11
  | _,_ => unit

theorem checked (a : Fin 3) (k : Fin 12) :
    ∃ m, ok a k.val m (bank a k.val) = true := by
  fin_cases a <;> fin_cases k
  · exact ⟨_,ready0_0⟩
  · exact ⟨_,ready0_1⟩
  · exact ⟨_,ready0_2⟩
  · exact ⟨_,ready0_3⟩
  · exact ⟨_,ready0_4⟩
  · exact ⟨_,ready0_5⟩
  · exact ⟨_,ready0_6⟩
  · exact ⟨_,ready0_7⟩
  · exact ⟨_,ready0_8⟩
  · exact ⟨_,ready0_9⟩
  · exact ⟨_,ready0_10⟩
  · exact ⟨_,ready0_11⟩
  · exact ⟨_,ready1_0⟩
  · exact ⟨_,ready1_1⟩
  · exact ⟨_,ready1_2⟩
  · exact ⟨_,ready1_3⟩
  · exact ⟨_,ready1_4⟩
  · exact ⟨_,ready1_5⟩
  · exact ⟨_,ready1_6⟩
  · exact ⟨_,ready1_7⟩
  · exact ⟨_,ready1_8⟩
  · exact ⟨_,ready1_9⟩
  · exact ⟨_,ready1_10⟩
  · exact ⟨_,ready1_11⟩
  · exact ⟨_,ready2_0⟩
  · exact ⟨_,ready2_1⟩
  · exact ⟨_,ready2_2⟩
  · exact ⟨_,ready2_3⟩
  · exact ⟨_,ready2_4⟩
  · exact ⟨_,ready2_5⟩
  · exact ⟨_,ready2_6⟩
  · exact ⟨_,ready2_7⟩
  · exact ⟨_,ready2_8⟩
  · exact ⟨_,ready2_9⟩
  · exact ⟨_,ready2_10⟩
  · exact ⟨_,ready2_11⟩

end T22.Moment.Cube
