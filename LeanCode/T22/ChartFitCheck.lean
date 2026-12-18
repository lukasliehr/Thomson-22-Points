import T22.ChartFitContinuous
import T22.ForceBernRoot

/-! Compare all coefficients of a restricted high-degree model with
a degree-five tensor in two packed inequalities. -/
noncomputable section
namespace T22.Price.Chart.Fit.Lift
open CAP CAP.Bernstein

def factor (p : Params) : ℕ :=
  Nat.shiftLeft (Nat.mul p.q1 (Nat.mul p.q2 p.q3) ^ p.n) 26

def room (p : Params) (e : ℕ) :=
  Nat.blt (Nat.add (rootBound p)
    (Nat.mul (factor p) (Nat.add (mass p.n) (Nat.shiftLeft (Nat.add 268435456 e) (3*p.n)))))
      (Nat.shiftLeft 1 (Nat.sub p.V 1))

def compare (p : Params) (e X d : ℕ) :=
  room p e &&
    (frcN (factor p) fun h =>
    frcN (Nat.mul h (binomJ p)) fun j =>
    frcN (Nat.mul e j) fun err =>
    frcN (Nat.add (rootP p X) (Nat.shiftLeft j 28)) fun pos =>
    frcN (Nat.add (rootN p X) (Nat.mul h (packed p.n p.V d))) fun neg =>
      UniPos.geTest p.V (cube p.n) (Nat.add pos err) neg &&
      UniPos.geTest p.V (cube p.n) (Nat.add neg err) pos)

def spec (n W h a b i j k : ℕ) : Params :=
  ⟨n,W,h,0,1,
    2*i-a,2,a-2*i,a,
    2*j-b,2,b-2*j,b,
    2*k-b,2,b-2*k,b⟩

def accept (w : Bool) (n W h e X i j k : ℕ) (r : Fin 12) :=
  compare (spec n W h (count w false) (count false w) i j k) e X (column w i j k r)

end T22.Price.Chart.Fit.Lift
