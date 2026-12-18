import T22.LeanCalRows
import T22.LeanCalCoverage
import T22.RankCalAll

/-! Reconstruct the calibrated comparison at every original address
that satisfies the completed mesh bound and the request mask. -/
namespace T22.Price.Cal.Compact

theorem valid (i : ℕ) (hi : i < Census.weak.size)
    (h : Stages.after_global.testBit i = false)
    (v : Rank.ValidCounts (Census.weak.row i))
    (e : MeshGate.Eligible 3 (Census.weak.row i)) :
    ∃ s, Calibrated (Census.weak.row i) s :=
  let ⟨_,hw⟩ := complete i (Nat.zero_le _) hi (require hi h v e)
  ⟨_,calibrated bank hw⟩

theorem exclude {Y : Config} {i : ℕ} (hi : i < Census.weak.size)
    (h : Stages.after_global.testBit i = false)
    (s : Census.State Y (Census.weak.row i))
    (b : Compatible Y (Census.weak.row i))
    (w : ¬ Census.Full Y (Census.weak.row i))
    (e : MeshGate.Eligible 3 (Census.weak.row i)) :
    ceiling < energy Y :=
  let ⟨_,ht⟩ := valid i hi h s.toValidCounts e
  calibrated_excludes ht s b w

end T22.Price.Cal.Compact
#print axioms T22.Price.Cal.Compact.valid
#print axioms T22.Price.Cal.Compact.exclude
