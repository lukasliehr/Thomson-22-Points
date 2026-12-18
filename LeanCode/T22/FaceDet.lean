import T22.FaceBase
import CAP.Enum.ListSound

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace T22.Face

set_option maxHeartbeats 1200000

def det (x y z : V) : ℝ :=
  x 0 * (y 1*z 2 - y 2*z 1) +
  x 1 * (y 2*z 0 - y 0*z 2) +
  x 2 * (y 0*z 1 - y 1*z 0)

def detI (i j k : Label) : ℤ :=
  (table i).x * ((table j).y*(table k).z - (table j).z*(table k).y) +
  (table i).y * ((table j).z*(table k).x - (table j).x*(table k).z) +
  (table i).z * ((table j).x*(table k).y - (table j).y*(table k).x)

theorem Box.sub {r e s f x y : ℝ} {p q : ℤ}
    (h : Box r e x p) (k : Box s f y q) :
    Box (r+s) (e+f) (x-y) (p-q) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem det_bound {x : Config} (hc : ∀ i, Cell (x i) (table i))
    (i j k : Label) :
    |10^12 * det (x i) (x j) (x k) - (detI i j k : ℝ)| ≤ 1800000000 :=
  have u := hc i
  have v := hc j
  have w := hc k
  have hx := u.fst.mul ((v.snd.mul w.thd).sub (v.thd.mul w.snd))
  have hy := u.snd.mul ((v.thd.mul w.fst).sub (v.fst.mul w.thd))
  have hz := u.thd.mul ((v.fst.mul w.snd).sub (v.snd.mul w.fst))
  have h := ((hx.add hy).add hz).err
  by
    unfold det detI
    convert h using 1 <;> ring_nf

theorem cramer (v x a b c : V) :
    det a b c * ⟪v,x⟫ = det x b c * ⟪v,a⟫ + det x c a * ⟪v,b⟫ + det x a b * ⟪v,c⟫ := by
  simp only [det, inner_xyz]
  ring

def vec (y z : V) : V :=
  !₂[y 1*z 2 - y 2*z 1, y 2*z 0 - y 0*z 2, y 0*z 1 - y 1*z 0]

theorem cross_dot (x y z : V) : ⟪vec y z,x⟫ = det x y z := by
  rw [real_inner_comm, inner_xyz]
  rfl

theorem det_left (x y z : V) :
    det x y z + det x z x + det x x y = det x y z := by
  unfold det
  ring

theorem det_mid (x y z : V) :
    det y y z + det y z x + det y x y = det x y z := by
  unfold det
  ring

theorem det_right (x y z : V) :
    det z y z + det z z x + det z x y = det x y z := by
  unfold det
  ring

end T22.Face
