import T22.ForceBands
/-!
Legendre addition for the degrees in the separation tables.
We use the real and imaginary parts of powers of the last two coordinates.
-/
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace T22.Force

theorem inner_xyz (x y : V) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 :=
  (T22.Rank.Zonal.point_dot x y).trans (by ring)

theorem unit_xyz {x : V} (hx : ‖x‖ = 1) : x 0^2 + x 1^2 + x 2^2 = 1 :=
  (show _ = ⟪x,x⟫ by rw [inner_xyz]; ring).trans (by simp [hx])

/-- Real and imaginary parts of (a + b i)^m. -/
def spin (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | m+1 => (a * (spin a b m).1 - b * (spin a b m).2,
            b * (spin a b m).1 + a * (spin a b m).2)

def phase (m : ℕ) (x y : V) :=
  (spin (x 1) (x 2) m).1 * (spin (y 1) (y 2) m).1 +
  (spin (x 1) (x 2) m).2 * (spin (y 1) (y 2) m).2

def planar (x y : V) := x 1 * y 1 + x 2 * y 2

theorem phase_zero (x y : V) : phase 0 x y = 1 := by simp [phase,spin]
theorem phase_one (x y : V) : phase 1 x y = planar x y := by simp [phase,spin,planar]

theorem phase_rec (x y : V) (m : ℕ) : phase (m+2) x y =
    2 * planar x y * phase (m+1) x y -
      ((x 1^2 + x 2^2)*(y 1^2 + y 2^2)) * phase m x y := by
  simp only [phase,spin,planar]
  ring

theorem phase_rec_unit {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (m : ℕ) :
    phase (m+2) x y = 2 * planar x y * phase (m+1) x y -
      ((1 - x 0^2)*(1 - y 0^2)) * phase m x y := by
  rw [phase_rec, show x 1^2 + x 2^2 = 1 - x 0^2 by linarith [unit_xyz hx],
    show y 1^2 + y 2^2 = 1 - y 0^2 by linarith [unit_xyz hy]]

end T22.Force
