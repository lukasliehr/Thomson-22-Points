import Mathlib.Tactic.IntervalCases
import T22.LocalStrongB32_0
import T22.LocalStrongB32_1
import T22.LocalStrongB32_2
import T22.LocalStrongB32_3
import T22.LocalStrongB32_4
import T22.LocalStrongB32_5
import T22.LocalStrongB32_6
import T22.LocalStrongB32_7
import T22.LocalStrongB32_8
import T22.LocalStrongB64_0
import T22.LocalStrongB64_1
import T22.LocalStrongB64_2
import T22.LocalStrongB64_3
import T22.LocalStrongB64_4
import T22.LocalStrongB64_5
import T22.LocalStrongB64_6
import T22.LocalStrongB64_7
import T22.LocalStrongB64_8

namespace T22.Packed.Bern
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def left : ℕ → ℤ
  | 0 => 640312423
  | 1 => 1330413469
  | 2 => 1063014581
  | 3 => 1029563014
  | 4 => 1029563014
  | 5 => 1029563014
  | 6 => 1029563014
  | 7 => 1029563014
  | 8 => 1029563014
  | _ => 0
def right : ℕ → ℤ
  | 0 => 1024695077
  | 1 => 2000000001
  | 2 => 1759971591
  | 3 => 1730441843
  | 4 => 1718904653
  | 5 => 1712755173
  | 6 => 1708933746
  | 7 => 1706328746
  | 8 => 1704439102
  | _ => 0

def cols : ℕ → ℕ → ℕ → ℕ
  | 32, 0 => B32_0.cols
  | 32, 1 => B32_1.cols
  | 32, 2 => B32_2.cols
  | 32, 3 => B32_3.cols
  | 32, 4 => B32_4.cols
  | 32, 5 => B32_5.cols
  | 32, 6 => B32_6.cols
  | 32, 7 => B32_7.cols
  | 32, 8 => B32_8.cols
  | 64, 0 => B64_0.cols
  | 64, 1 => B64_1.cols
  | 64, 2 => B64_2.cols
  | 64, 3 => B64_3.cols
  | 64, 4 => B64_4.cols
  | 64, 5 => B64_5.cols
  | 64, 6 => B64_6.cols
  | 64, 7 => B64_7.cols
  | 64, 8 => B64_8.cols
  | _, _ => fun _ => 0

def grid (depth tag : ℕ) : ℕ → ℝ := gridAt depth (left tag) (right tag)

structure Good (m t : ℕ) : Prop where
  aligned : ∀ c : Fin 8, columnOK (m*16) (cols m t c.val) = true
  verified : checkRows m (coeffs (cols m t)) (left t) (right t) = true

theorem good {m t : ℕ} (hm : m = 32 ∨ m = 64) (ht : t < 9) : Good m t := by
  rcases hm with rfl|rfl <;> interval_cases t
  · exact ⟨B32_0.colBounds,B32_0.checked⟩
  · exact ⟨B32_1.colBounds,B32_1.checked⟩
  · exact ⟨B32_2.colBounds,B32_2.checked⟩
  · exact ⟨B32_3.colBounds,B32_3.checked⟩
  · exact ⟨B32_4.colBounds,B32_4.checked⟩
  · exact ⟨B32_5.colBounds,B32_5.checked⟩
  · exact ⟨B32_6.colBounds,B32_6.checked⟩
  · exact ⟨B32_7.colBounds,B32_7.checked⟩
  · exact ⟨B32_8.colBounds,B32_8.checked⟩
  · exact ⟨B64_0.colBounds,B64_0.checked⟩
  · exact ⟨B64_1.colBounds,B64_1.checked⟩
  · exact ⟨B64_2.colBounds,B64_2.checked⟩
  · exact ⟨B64_3.colBounds,B64_3.checked⟩
  · exact ⟨B64_4.colBounds,B64_4.checked⟩
  · exact ⟨B64_5.colBounds,B64_5.checked⟩
  · exact ⟨B64_6.colBounds,B64_6.checked⟩
  · exact ⟨B64_7.colBounds,B64_7.checked⟩
  · exact ⟨B64_8.colBounds,B64_8.checked⟩

end
end T22.Packed.Bern
