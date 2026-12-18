import T22.PriceChartRun
import T22.ParamSparseFast
import T22.ParamChartTicket
import T22.ChartFitPass

/-! A chart receipt is bound to its original weak-stream position.
A kernel check of the two masks shows that intervening rows require
no receipt. A prefix and the complementary suffix compose directly. -/
noncomputable section
namespace T22.Price.Chart.Book
open CAP CAP.Enum Stages

def Receipt (i : ℕ) :=
  ∃ (d : Detail) (a : ℕ), d.valid (Census.weak.row i) a = true ∧ Ordered d (Census.weak.row i)

def Window (a b : ℕ) :=
  ∀ i, a ≤ i → i < b → after_global.testBit i = true → after_charts.testBit i = false → Receipt i

def From (a : ℕ) := Window a Census.weak.size

def alone (a b k : ℕ) :=
  allBelow (fun j =>
    !after_global.testBit (a+j) || after_charts.testBit (a+j) || Nat.beq (a+j) k) (b-a)

variable {i a b c k : ℕ} {d : Detail} {z : ℕ}

theorem leaf (h : Receipt k) (e : alone a b k = true) : Window a b :=
  fun i l u ha hb =>
    have r := (allBelow_iff _ _).mp e (i-a) (by omega)
    by
      simp only [Nat.add_sub_of_le l,ha,hb,Bool.not_true,Bool.false_or,Nat.beq_eq] at r
      exact r.symm ▸ h

theorem join (x : Window a b) (y : Window b c) : Window a c :=
  fun i hi hj => if e : i < b then x i hi e else y i (le_of_not_gt e) hj

theorem settle (x : Window 0 b) (h : From b) : FirstCharts :=
  fun i hi => join x h i (Nat.zero_le _) hi

def rig := Batch.Fast.rig Batch.Rapid.check

theorem fast (h : d.valid (Census.weak.row i) z = true)
    (r : Batch.Done rig (Census.weak.row i) d 0 22) : Receipt i :=
  have h0 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2
  ⟨_,_,h,Batch.Fast.tested Batch.Rapid.check_ok h0 (Batch.completed r)⟩

end T22.Price.Chart.Book
#print axioms T22.Price.Chart.Book.fast
