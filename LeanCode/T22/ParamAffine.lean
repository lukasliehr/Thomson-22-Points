import T22.ParamAffineBlocks
import T22.ParamAffineSound

/-! Every affine envelope covers the exact integer coefficient in the
degree-five price tensor for the same box, corner and coordinate. -/
namespace T22.Price.Chart.Affine

theorem addr_lt (w : Bool) (i j k : ℕ)
    (hi : i < Fit.count w false) (hj : j < Fit.count false w) (hk : k < Fit.count false w) :
    addr w i j k < count w := by
  cases w <;> norm_num [addr,count,Fit.count] at * <;> omega

theorem raw_eq (w : Bool) (i j k : ℕ) (r : Fin 12) :
    raw w r (addr w i j k) = Fit.column w i j k r := by
  cases w <;> simp [raw,addr,Fit.column,Fit.index,add_assoc]

theorem bounds (w : Bool) (i j k : ℕ)
    (hi : i < Fit.count w false) (hj : j < Fit.count false w) (hk : k < Fit.count false w)
    (a b c : Fin 6) (r : Fin 12) :
    let u := addr w i j k
    let v := Fit.tensor w i j k a b c r -
      a.val*val w r 2 u - b.val*val w r 3 u - c.val*val w r 4 u
    val w r 0 u ≤ v ∧ v ≤ val w r 1 u := by
  have hn := addr_lt w i j k hi hj hk
  simpa only [raw_eq,Fit.tensor] using signs hn (accepted hn r) a b c

end T22.Price.Chart.Affine
#print axioms T22.Price.Chart.Affine.widths
#print axioms T22.Price.Chart.Affine.bounds
