import T22.MomentWeak2
import T22.MomentWeak3
import T22.MomentWeak4
import T22.MomentWeak5
import T22.MomentAngleFit
import T22.LocalAngleAccurate
import T22.MomentStars

/-! The weak triangle uses one degree-16 model for each kind of angle.
Only 149 terminal boxes are needed for the four polynomial residuals. -/
noncomputable section
namespace T22.Moment.Theta.Inserted
open CAP.Bernstein

variable {x y z : ℝ}

abbrev Base (x : ℝ) := x ∈ Set.Icc (0.334978:ℝ) 0.475
abbrev Side (x : ℝ) := x ∈ Set.Icc (0.515:ℝ) 0.795

theorem base_eq (hx : Base x) : ((params.c1:ℝ)-params.o1)/params.q1 ≤ weak x ∧
    weak x ≤ ((params.c1:ℝ)+params.w1-params.o1)/params.q1 := by
  norm_num [params,weak]
  constructor <;> linarith only [hx.1,hx.2]

theorem side_eq (hx : Side x) : ((params.c1:ℝ)-params.o1)/params.q1 ≤ rim x ∧
    rim x ≤ ((params.c1:ℝ)+params.w1-params.o1)/params.q1 := by
  norm_num [params,rim]
  constructor <;> linarith only [hx.1,hx.2]

theorem lower {p q : Bool} {data : ℕ} {tree : Tree}
    (hb : CAP.Bernstein.check params data tree = true)
    (hm : T22.Rank.Symbolic.Poly.check params data 1 (expr p q) = true)
    (hx : Base x) (hy : Side y) (hz : Side z) :
    price p q x y z + 1/4000000 ≤ sign q * Weak.Model.fit p x y z :=
  have hp := (CAP.Bernstein.check_sound params data tree hb (weak x) (rim y) (rim z)
    (base_eq hx).1 (base_eq hx).2 (side_eq hy).1 (side_eq hy).2 (side_eq hz).1 (side_eq hz).2).1
  have he := T22.Rank.Symbolic.Poly.check_sound hm (weak x) (rim y) (rim z)
  by rw [expr_val, Nat.cast_one, one_mul] at he; linarith only [hp,he]

theorem compare (p q : Bool) (hx : Base x) (hy : Side y) (hz : Side z) :
    price p q x y z + 1/4000000 ≤ sign q * Weak.Model.fit p x y z :=
  match p,q with
  | false,false => lower check2 eqn2 hx hy hz
  | false,true => lower check3 eqn3 hx hy hz
  | true,false => lower check4 eqn4 hx hy hz
  | true,true => lower check5 eqn5 hx hy hz

theorem signed (h : ∀ p, Weak.Model.Accurate p) (p q : Bool)
    (hx : Base x) (hy : Side y) (hz : Side z) :
    price p q x y z ≤ sign q * (if p then Strong.angle y x z else Strong.angle x y z) :=
  have low := compare p q hx hy hz
  have err := abs_le.mp (h p x y z hx hy hz)
  by cases p <;> cases q <;> norm_num [sign] at low err ⊢ <;> linarith only [low,err.1,err.2]

theorem boundary (h : ∀ p, Weak.Model.Accurate p) (q : Bool) : Theta.Boundary q :=
  fun _ _ _ hx hy hz => ⟨signed h false q hx hy hz,signed h true q hx hy hz⟩

theorem supports (h : ∀ p, Weak.Model.Accurate p) : Marked.Supports :=
  ⟨Symbolic.signed Strong.Model.accurate,boundary h⟩

end T22.Moment.Theta.Inserted
