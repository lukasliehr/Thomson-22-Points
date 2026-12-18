import T22.FaceMapDegrees

/-! C07. Sum the four triple classes with their separate losses.
The analytic lower bounds supplied to Summed are explicit inputs.
Every constant and coefficient transformation in this module is exact. -/
noncomputable section
namespace T22.DrawingCounts
open scoped RealInnerProductSpace
open T22.Drawing

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  constant : ℤ
  zonal : List ℤ
  loss0 : ℤ
  loss1 : ℤ
  loss2 : ℤ
  loss3 : ℤ

namespace Row
variable {Y : Config}

/-- The losses are on the common scale 2^49 × 10^9.
All other row entries are on the dyadic scale 2^49. -/
def squareSum (r : Row) : ℤ := (r.zonal.map fun z => z*z).sum

def summed (r : Row) (s : DrawingStats Y) : Prop :=
  1540 * ((r.constant : ℝ) / 2^49) - 22 * ((r.squareSum : ℝ) / 2^98) ≤
  energy Y + ((r.a : ℝ) * s.edges + (r.b : ℝ) * s.triangles + (r.c : ℝ) * wedges Y + r.d) / 2^49 +
    ((1540 - 20*(s.edges : ℝ) + wedges Y - s.triangles)*r.loss0 +
     (20*(s.edges : ℝ) - 2*wedges Y + 3*s.triangles)*r.loss1 +
     ((wedges Y : ℝ) - 3*s.triangles)*r.loss2 + (s.triangles : ℝ)*r.loss3) / (2^49 * 10^9)

def A (r : Row) : ℤ := r.a * 10^9 + 20*(r.loss1-r.loss0)
def B (r : Row) : ℤ := r.b * 10^9 - r.loss0 + 3*r.loss1 - 3*r.loss2 + r.loss3
def C (r : Row) : ℤ := r.c * 10^9 + r.loss0 - 2*r.loss1 + r.loss2
def L (r : Row) : ℤ :=
  ((1540*r.constant - r.d)*10^9 - 1540*r.loss0 + 80*r.B + 330*r.C)*2^49 -
  22*r.squareSum*10^9 - 185287536150*2^98

set_option maxHeartbeats 1200000 in
theorem expanded {r : Row} {s : DrawingStats Y} (hu : energy Y ≤ 185.28753615)
    (h : r.summed s) :
    r.L ≤ ((r.A + 2*r.B + 10*r.C)*s.edges + r.B * H s + r.C * defect s)*2^49 :=
  have hp : 1540 * ((r.constant : ℝ) / 2^49) - 22 * ((r.squareSum : ℝ) / 2^98) ≤
      energy Y + ((r.a : ℝ)*s.edges + (r.b : ℝ)*s.triangles + (r.c : ℝ)*wedges Y + r.d) / 2^49 +
      ((1540 - 20*(s.edges : ℝ) + wedges Y - s.triangles)*r.loss0 +
      (20*(s.edges : ℝ) - 2*wedges Y + 3*s.triangles)*r.loss1 +
      ((wedges Y : ℝ) - 3*s.triangles)*r.loss2 + (s.triangles : ℝ)*r.loss3) / (2^49 * 10^9) := h
  have he : (r.L : ℝ) ≤ ((r.A + 2*(r.B : ℝ) + 10*r.C)*s.edges +
       (r.B : ℝ) * H s + (r.C : ℝ) * defect s)*2^49 := by
    simp only [L,A,B,C,H,defect,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,Int.cast_natCast]
    linarith only [hu,hp]
  by exact_mod_cast he

theorem exact_coefficients {r : Row} {s : DrawingStats Y}
    (hu : energy Y ≤ 185.28753615) (h : r.summed s) {a b c l : ℤ}
    (e : r.A + 2*r.B + 10*r.C = a ∧ r.B = b ∧ r.C = c ∧ r.L = l) :
    l ≤ (a*s.edges + b * H s + c * defect s)*2^49 :=
  by simpa only [← e.1,← e.2.1,← e.2.2.1,← e.2.2.2] using expanded hu h

end Row
end T22.DrawingCounts
