import T22.PoolStage0
import T22.PoolStage32
import T22.PoolStage64
import T22.PoolStage96

namespace T22.Census.Compact
theorem reduced : Window 0 113 :=
  (join (join stage0 stage32) (join stage64 stage96))

theorem second {Y : Config} {q : ℕ} (v : State Y q) (hb : Price.Compatible Y q)
    (e : Price.MeshGate.Eligible 3 q) (h : residual.has q) : split.has q :=
  finish reduced v hb e h
#print axioms second
end T22.Census.Compact
