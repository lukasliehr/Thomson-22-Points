import T22.RankThin0
import T22.RankThin24
import T22.RankThin48
import T22.RankThin72

/-! The full-contact rank reduction starts at the original split
address, using the same degree bound already proved for the atlas. -/
namespace T22.Census

namespace Thin
theorem all : Window 0 96 :=
  (join (join batch0 batch24) (join batch48 batch72))

end Thin

theorem thin_reduction {Y : Config} {q : ℕ} (h : State Y q)
    (full : Full Y q) (nc : Drawing.NoCross Y 0.470)
    (eligible : Price.MeshGate.Eligible 3 q) (m : split.has q)
    (ne : q ≠ split.row 63626) : fullLeft.has q :=
  Thin.finish Thin.all h full nc eligible m ne

#print axioms thin_reduction
end T22.Census
