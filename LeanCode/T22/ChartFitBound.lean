import T22.ChartFitResult
import T22.ChartHeightModel

/-! Interpret one complete computation over the cells of a chart. -/
noncomputable section
namespace T22.Price.Chart.Fit.Lift
open CAP CAP.Bernstein

def Job.origin (m : Job) := spec m.n m.W m.h 1 1 0 0 0
def Job.reference (m : Job) (x y z : ℝ) := pEval m.origin m.data x y z / 2^52

theorem coord_unit (w r : Bool) (i : ℕ) (u : ℝ) :
    localCoord (count w r) i u = Height.unit w r (coord w r i u) := by
  cases w <;> cases r <;> norm_num [localCoord,Height.unit,coord,count,lo,hi,width] <;> ring

theorem Job.bound {m : Job} (hw : 1 ≤ m.W) (hn : 5 ≤ m.n)
    (d : dataOk m.origin m.data = true) (proofs : m.sectionOK 0 m.size)
    {i j k : ℕ} (hi : i < count m.weak false) (hj : j < count false m.weak)
    (hk : k < count false m.weak) {u v t : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |2^26*m.reference (Height.unit m.weak false (coord m.weak false i u))
       (Height.unit false m.weak (coord false m.weak j v))
       (Height.unit false m.weak (coord false m.weak k t)) -
       eval u v t (fun a b c => (tensor m.weak i j k a b c m.r : ℝ))| ≤ (m.err:ℝ) := by
  let n := count m.weak false
  let l := count false m.weak
  let p := spec m.n m.W m.h n l i j k
  have e₁ : 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hi)
  have e₂ : 1 ≤ l := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hj)
  have inp : dataOk p m.data = true := d
  have chk : compare p m.err m.data (column m.weak i j k m.r) = true :=
    Job.result_ok proofs hi hj hk
  have q := compare_ok u v t hu hv ht (localCoord n i u) (localCoord l j v) (localCoord l k t)
    (by simpa only [Nat.cast_ofNat] using! axis_scale e₁ i u)
    (by simpa only [Nat.cast_ofNat] using! axis_scale e₂ j v)
    (by simpa only [Nat.cast_ofNat] using! axis_scale e₂ k t)
    hw hn e₁ e₂ e₂ inp chk
  have shift (r : ℝ) : 2^26*(r/2^52) = r/2^26 := by ring
  rw [offset,← coord_unit,← coord_unit,← coord_unit, reference,shift]
  exact q

end T22.Price.Chart.Fit.Lift
