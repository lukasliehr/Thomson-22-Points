import T22.PriceChartChecks
import T22.ParamTensorPacked
import T22.ChartFitAccurate

/-! Each interval of smaller endpoint labels can be reduced separately.
Only the original ordered graph and the same detail record are used. -/
noncomputable section
namespace T22.Price.Chart.Batch
open CAP CAP.Enum Rank.Labels Strong
open Tri (Weight)

abbrev Solver := ℕ → Detail → Vertex → Vertex → Bool

def Window (f : Solver) (q : ℕ) (d : Detail) (c n : ℕ) :=
  allBelow (fun t => allV (f q d (vertex (c+t)))) (n-c)

def Done (f : Solver) (q : ℕ) (d : Detail) (c n : ℕ) :=
  ∀ j, c ≤ j → j < n → allV (f q d (vertex j)) = true

variable {f : Solver} {q : ℕ} {d : Detail} {c m n : ℕ}

theorem prove (h : Window f q d c n = true) : Done f q d c n :=
  fun j lo hi =>
    have e := (allBelow_iff _ _).mp h (j-c) (by omega)
    by rw [Nat.add_sub_of_le lo] at e; exact e

theorem append (a : Done f q d c m) (b : Done f q d m n) : Done f q d c n :=
  fun j lo hi => if e : j < m then a j lo e else b j (le_of_not_gt e) hi

theorem completed (h : Done f q d 0 22) : allPairs (f q d) = true :=
  (allBelow_iff _ _).mpr fun j hi => h j (Nat.zero_le _) hi

theorem order (hq : q < 2^234) (h : Done rig q d 0 22) : Ordered d q :=
  tested Tri.packed_sound hq (completed h)

theorem done {addr : ℕ} (h : d.valid q addr = true) (r : Done rig q d 0 22) :
    Cell.Closed q Cell.start :=
  closed Fit.accurate Tri.packed_sound h (completed r)

end T22.Price.Chart.Batch
