import T22.ChartFitBase
import T22.ChartHeightRows
import CAP.Wsos.Cheb

/-! Shared degree-eleven height approximants. The first tensor is for
a face of three contacts. The other two approximate the heights above
the inserted diagonal and a rim, respectively. -/
noncomputable section
namespace T22.Price.Chart.Fit.Height
open CAP.Wsos Finset

def data : Fin 3 → List ℕ := ![rows0,rows1,rows2]

def num (d : Fin 3) (i j k : ℕ) : ℤ :=
  (CAP.slot 56 ((data d).getD k 0) (12*j+i) : ℤ) - 2^55

def poly (d : Fin 3) (u v t : ℝ) : ℝ :=
  (∑ i ∈ range 12, ∑ j ∈ range 12, ∑ k ∈ range 12,
    (num d i j k : ℝ) * tV u i * tV v j * tV t k) / 2^52

def unit (weak rim : Bool) (x : ℝ) :=
  (2*x-lo weak rim-hi weak) / width weak rim

def approximation (w : Bool) (x y z : ℝ) (a : Fin 3) : ℝ :=
  let u := unit w false x
  let v := unit false w y
  let t := unit false w z
  if w then ![poly 1 u v t, poly 2 u v t, poly 2 u t v] a
  else ![poly 0 u v t, poly 0 v t u, poly 0 t u v] a

def col (a : Fin 3) : Fin 12 := ⟨3*a.val+5,by omega⟩

def Accurate := ∀ (w : Bool) {x y z : ℝ}, x ∈ box w false → y ∈ box false w →
    z ∈ box false w → ∀ a, |value x y z (col a) - approximation w x y z a| ≤ 5/10^6

end T22.Price.Chart.Fit.Height
