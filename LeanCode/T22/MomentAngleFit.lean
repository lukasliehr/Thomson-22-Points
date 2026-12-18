import T22.MomentAngleBern

/-! The two signed angle polynomials for all-contact triangles follow
from the same approximate angle law. The Kronecker equalities account
for all 1,331 coefficients in each case. -/
noncomputable section
namespace T22.Moment.Theta.Symbolic
open CAP.Bernstein T22.Strong.Model T22.Rank.Symbolic.Poly
open scoped RealInnerProductSpace

variable {x y z : ℝ}

abbrev Band (x : ℝ) := x ∈ Set.Icc (0.475:ℝ) 0.795

theorem bounds (hx : Band x) : ((params.c1:ℝ) - params.o1) / params.q1 ≤ unit x ∧
    unit x ≤ ((params.c1:ℝ) + params.w1 - params.o1) / params.q1 :=
  by
    norm_num [params,unit]
    constructor <;> linarith only [hx.1,hx.2]

theorem lower {p : Bool} {data : ℕ} {tree : Tree}
    (hb : CAP.Bernstein.check params data tree = true)
    (hm : T22.Rank.Symbolic.Poly.check params data 1 (test p) = true)
    (hx : Band x) (hy : Band y) (hz : Band z) :
    contact p x y z + 2/1000000 ≤ sign p * fit x y z :=
  have hp := (CAP.Bernstein.check_sound params data tree hb (unit x) (unit y) (unit z)
    (bounds hx).1 (bounds hx).2 (bounds hy).1 (bounds hy).2 (bounds hz).1 (bounds hz).2).1
  have he := T22.Rank.Symbolic.Poly.check_sound hm (unit x) (unit y) (unit z)
  by
    rw [test_value, Nat.cast_one, one_mul] at he
    linarith only [hp,he]

theorem contact_lower (p : Bool) (hx : Band x) (hy : Band y) (hz : Band z) :
    contact p x y z + 2/1000000 ≤ sign p * fit x y z :=
  match p with
  | false => lower check0 match0 hx hy hz
  | true => lower check1 match1 hx hy hz

theorem signed (h : Strong.Model.Accurate) (p : Bool) : Theta.Interior p :=
  fun x y z hx hy hz =>
    have low := contact_lower p hx hy hz
    have err := abs_le.mp (h x hx y hy z hz)
    by cases p <;> norm_num [sign] at low ⊢ <;> linarith only [low,err.1,err.2]

end T22.Moment.Theta.Symbolic
