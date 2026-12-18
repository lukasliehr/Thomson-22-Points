import T22.PriceChartDetail

/-! Transport the two coupling vectors into the common positive-height
chart. Swapping the endpoints reverses only the difference coordinate. -/
noncomputable section
namespace T22.Price.Chart
open Rank.Labels Strong CAP
open Rank (Label)
open Nonedge (Input)
open scoped Classical RealInnerProductSpace
set_option maxHeartbeats 1200000

abbrev Coeff := Fin 3 → ℤ

def hit (f : Coeff) (v : V) :=
  (f 0:ℝ)*v 0 + (f 1:ℝ)*v 1 + (f 2:ℝ)*v 2

def flip (f : Coeff) : Coeff := fun i => if i.val = 1 then - f i else f i

theorem hit_reverse (f : Coeff) (x y z : ℝ) :
    hit (flip f) (shape x y z 1) = hit f (shape x z y 1) := by
  have e : delta x z y = delta x y z := by unfold delta; ring
  simp only [hit,flip,shape,point,e,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    show ∀ a b c : ℝ, (![a,b,c] : Fin 3 → ℝ) 2 = c from fun _ _ _ => rfl]
  norm_num
  ring

def link (n : Input) (i j k : Label) : Coeff :=
  fun l =>
    let a := Input.coord n.a i j l
    let b := Input.coord n.b i j l
    if k = n.atFst i j then 2*(a+b) else if l.val=2 then 2*(b-a) else 2*(a-b)

theorem link_eq (d : Detail) (i j k : Label) (x y z : ℝ) :
    hit (link d.input i j k) (shape x y z 1) = 2^30 * d.plan.faceLink i j k x y z := by
  change _ = 2^30 * (if k = d.input.atFst i j then
    ⟪Input.vec d.input.a i j + Input.vec d.input.b i j,shape x y z 1⟫
    else ⟪Input.vec d.input.a i j - Input.vec d.input.b i j,shape x y z (-1)⟫)
  by_cases h : k = d.input.atFst i j <;>
    simp only [link,h,if_pos,if_neg,hit,Rank.inner_xyz,PiLp.add_apply,PiLp.sub_apply,
      Input.vec,shape,point,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      show ∀ a b c : ℝ, (![a,b,c] : Fin 3 → ℝ) 2 = c from fun _ _ _ => rfl] <;>
    norm_num <;> ring

structure Part where
  fixed : ℤ
  axes : Tri.Vec
  coords : Coeff
  diag : ℤ

def Part.value (r : Part) (x y z : ℝ) :=
  (r.fixed:ℝ) + 2^26 * (Tri.sum r.axes (fun i => Edge.basis x i) +
    hit r.coords (shape x y z 1) - r.diag * turn x y z)

def Part.reverse (r : Part) : Part := { r with coords := flip r.coords }

theorem Part.reverse_value (r : Part) (x y z : ℝ) :
    r.reverse.value x y z = r.value x z y :=
  have e : turn x z y = turn x y z := by
    rw [turn,turn,angle_rev x y z,add_comm (angle y x z)]
  by rw [Part.value,Part.value,Part.reverse,hit_reverse r.coords,e]

end T22.Price.Chart
