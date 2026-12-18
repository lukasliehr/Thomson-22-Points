import T22.TwoHorner

noncomputable section
namespace T22.Two.Program
open ForcePlain
open ForceCross (R)

def three (t r s v : R) :=
  let x := R.nat 1000*t - R.nat 435
  let y := R.nat 515 - R.nat 1000*t
  (R.nat 25*y^2 + R.nat 4*x*y)*r + (R.nat 46*x*y+x^2)*s + R.nat 24*x^2*v

def grouped (k : Kind) (r s v h l o : R) :=
  let t := R.onevar 2
  combineR k (three t r s v) (three t h l o) (detR t (R.onevar 0) (R.onevar 1))

theorem grouped_eq (k : Kind) {r s v h l o : R} (x y z : ℝ)
    (r' : r.val x y z = cosine w435 z x y)
    (s' : s.val x y z = cosine w475 z x y)
    (v' : v.val x y z = cosine w515 z x y)
    (h' : h.val x y z = sine w435 z x y)
    (l' : l.val x y z = sine w475 z x y)
    (o' : o.val x y z = sine w515 z x y) :
    (grouped k r s v h l o).val x y z = shared k z x y := by
  simp only [grouped,combineR_eq,three,R.val_add,R.val_sub,R.val_nat,R.val_pow,R.val_mul,
    Nat.cast_ofNat,detR_eq,R.val_var,r',s',v',h',l',o',shared,blend,wt₀,wt₁,wt₂,xw,yw]
  rfl

end T22.Two.Program
