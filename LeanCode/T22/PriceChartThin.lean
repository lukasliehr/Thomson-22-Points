import T22.PriceTrim
import T22.LocalCalThree

/-! Alternative comparison at an original weak-stream index. The lower
defect count applies to the same admissible configuration throughout. -/
noncomputable section
namespace T22.Price.Trim

theorem three {q w : ℕ} {p : Replay.Payload} (h : Fresh.three q p w = true) :
    ¬ Live q :=
  fun ⟨Y,s,b,n,d⟩ => Fresh.three_excludes h Y s b n d

theorem combine {c : ℕ} (h : Window 0 c) (s : Chart.Book.From c) :
    Window 0 Census.weak.size := join h (base s)

end T22.Price.Trim
#print axioms T22.Price.Trim.three
