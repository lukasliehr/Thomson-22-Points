import T22.ChartFitBase
import T22.ChartFitData

/-! The packed integer column and its degree-five tensor interpretation. -/
noncomputable section
namespace T22.Price.Chart.Fit
open CAP

def index (w : Bool) (i j k : ℕ) :=
  if w then Nat.add 512 (Nat.add (Nat.mul 144 i) (Nat.add (Nat.mul 12 j) k))
  else Nat.add (Nat.mul 64 i) (Nat.add (Nat.mul 8 j) k)

def column (w : Bool) (i j k : ℕ) (r : Fin 12) :=
  CAP.slot 13824 (cell (index w i j k)) r.val

def tensor (w : Bool) (i j k : ℕ) (a b c : Fin 6) (r : Fin 12) : ℤ :=
  (CAP.slot 64 (column w i j k r) (36*a.val+6*b.val+c.val):ℤ) - 2^28

def Accurate : Prop :=
  ∀ (w : Bool) (i j k : ℕ), i < count w false → j < count false w → k < count false w →
  ∀ (u v t : ℝ), u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
  ∀ r : Fin 12,
   |2^26 * value (coord w false i u) (coord false w j v) (coord false w k t) r -
       eval u v t (fun a b c => (tensor w i j k a b c r : ℝ))| ≤
     if r.val < 3 then (1100:ℝ) else 810

end T22.Price.Chart.Fit
