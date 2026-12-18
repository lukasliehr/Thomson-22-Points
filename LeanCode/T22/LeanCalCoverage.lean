import T22.LeanCalCore
import T22.PoolSweepCheck

/-! A single valence mask handles the 1,024 graph slots in one packed
word. Every valid, eligible graph missing from the chart bank must
have its original index selected for calibration. -/
noncomputable section
namespace T22.Price.Cal.Compact
open CAP CAP.Enum Census Census.Sweep
set_option maxRecDepth 800
set_option maxHeartbeats 350000
set_option Elab.async false

def test (s : Stream) (a c i j d : ℕ) :=
  a.testBit i || c.testBit i || d.testBit (234*j) ||
    Nat.ble s.size i

def piece (proj : ℕ → ℕ) (s : Stream) (n a c b : ℕ) :=
  frcN (proj (s.blocks.getD b 0)) fun d =>
    allBelow (fun j => test s a c (j+b*1024) j d) n

theorem cell (s : Stream) (n a c b d j i : ℕ) (hj : j < n)
    (h : allBelow (fun t => test s a c (t+b*1024) t d) n = true)
    (ht : j+b*1024=i) (hg : a.testBit i = false)
    (no : Nat.ble s.size i = false) (hz : d.testBit (234*j) = false) :
    c.testBit i = true :=
  have hh := (allBelow_iff (fun t => test s a c (t+b*1024) t d) n).mp h j hj
  by simpa only [test,ht,hg,hz,no,Bool.false_or,Bool.or_false] using hh

theorem choose (proj : ℕ → ℕ) (safe : ∀ w j, j < slots →
    Rank.ValidCounts (Sweep.row w j) → MeshGate.Eligible 3 (Sweep.row w j) →
    Sweep.row (proj w) j = 0)
    (s : Stream) (n : ℕ) (hn : n = 1024) (a c : ℕ) (hsize : s.size = 16060) {i : ℕ} (hi : i < s.size)
    (gate : a.testBit i = false) (v : Rank.ValidCounts (s.row i))
    (e : MeshGate.Eligible 3 (s.row i)) (full : allBelow (piece proj s n a c) 16 = true) :
    c.testBit i = true :=
  have lo : i/1024 < 16 := by omega
  have lim : i%1024 < 1024 := Nat.mod_lt _ (by decide)
  have q : Sweep.row (s.blocks.getD (i/1024) 0) (i%1024) = s.row i :=
    by simp only [Sweep.row,slot,Nat.mul_eq,mask_eq,Stream.row]
  have valid := safe (s.blocks.getD (i/1024) 0) (i%1024) lim (q.symm ▸ v) (q.symm ▸ e)
  have ok := (allBelow_iff (piece proj s n a c) 16).mp full (i/1024) lo
  have ht : i%1024 + i/1024*1024 = i :=
    (congrArg (i%1024 + ·) (Nat.mul_comm _ _)).trans (Nat.mod_add_div _ _)
  have no : Nat.ble s.size i = false :=
    Bool.eq_false_iff.mpr fun h => hi.not_ge (Nat.ble_eq.mp h)
  have hz : (proj (s.blocks.getD (i/1024) 0)).testBit (234*(i%1024)) = false :=
    (Sweep.bit (proj (s.blocks.getD (i/1024) 0)) (i%1024)).symm.trans
      (show (Sweep.row (proj (s.blocks.getD (i/1024) 0)) (i%1024)).testBit 0 = false from by rw [valid];rfl)
  cell s n a c (i/1024) (proj (s.blocks.getD (i/1024) 0)) (i%1024) i
    (lim.trans_eq hn.symm) ok ht gate no hz

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem packed :
    allBelow (piece deny Census.weak 1024 Stages.after_global selected) 16 = true :=
  by decide +kernel

theorem require {i : ℕ} (hi : i < Census.weak.size)
    (gate : Stages.after_global.testBit i = false)
    (v : Rank.ValidCounts (Census.weak.row i)) (e : MeshGate.Eligible 3 (Census.weak.row i)) :
    selected.testBit i = true :=
  choose deny deny_live Census.weak 1024 rfl Stages.after_global selected rfl hi gate v e packed

end T22.Price.Cal.Compact
#print axioms T22.Price.Cal.Compact.require
