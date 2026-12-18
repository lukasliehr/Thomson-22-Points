import T22.ParamDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Table 1. The integers in each row describe a vector
`(a + s b) u^p v^q`. The checked permutation uses all unordered pairs.
The census argument follows T18.HeightOrbit, adapted to these coordinates. -/
noncomputable section
open scoped RealInnerProductSpace
namespace T22.Spectrum

abbrev Triple := ℤ × ℤ × ℤ
abbrev Row := Triple × Triple × ℕ × ℕ
abbrev Code := ℤ × ℤ × ℤ × ℕ × ℕ

def rows : Fin 22 → Row :=
  ![((1, 0, 0), (0, 0, 0), 0, 0),
   ((-1, 0, 1), (0, 1, 0), 1, 0),
   ((1, -1, 0), (0, 0, 1), 1, 0),
   ((-1, 0, 0), (0, 0, 0), 0, 0),
   ((-1, 0, -1), (0, -1, 0), 1, 0),
   ((1, -1, -1), (0, 0, 0), 0, 1),
   ((0, 1, 0), (0, 0, 0), 0, 0),
   ((0, 0, -1), (0, 0, 0), 0, 0),
   ((-1, 1, -1), (0, 0, 0), 0, 1),
   ((0, 1, -1), (1, 0, 0), 1, 0),
   ((0, -1, 1), (1, 0, 0), 1, 0),
   ((0, -1, 0), (0, 0, 0), 0, 0),
   ((1, 0, 1), (0, -1, 0), 1, 0),
   ((1, 1, 1), (0, 0, 0), 0, 1),
   ((-1, 1, 0), (0, 0, 1), 1, 0),
   ((1, 0, -1), (0, 1, 0), 1, 0),
   ((-1, -1, 0), (0, 0, -1), 1, 0),
   ((0, 0, 1), (0, 0, 0), 0, 0),
   ((0, -1, -1), (-1, 0, 0), 1, 0),
   ((1, 1, 0), (0, 0, -1), 1, 0),
   ((-1, -1, 1), (0, 0, 0), 0, 1),
   ((0, 1, 1), (-1, 0, 0), 1, 0)]

def dot (a b : Triple) : ℤ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

def code (ij : Fin 22 × Fin 22) : Code :=
  let (a,b,p,q) := rows ij.1
  let (c,d,r,t) := rows ij.2
  (dot a c, dot a d + dot b c, dot b d, p+r, q+t)

def u (s : ℝ) := (Real.sqrt (2+s^2))⁻¹
def v : ℝ := (Real.sqrt 3)⁻¹

def atRow (s : ℝ) (row : Row) : V :=
  let (a,b,p,q) := row
  let z := u s ^ p * v ^ q
  !₂[(a.1 + s*b.1)*z, (a.2.1 + s*b.2.1)*z, (a.2.2 + s*b.2.2)*z]

def value (s : ℝ) (c : Code) : ℝ :=
  let (a,b,d,p,q) := c
  (a + b*s + d*s^2) * u s ^ p * v ^ q

def cost (s : ℝ) (c : Code) : ℝ := (Real.sqrt (2 - 2 * value s c))⁻¹

def pairs : List (Fin 22 × Fin 22) :=
  ((List.finRange 22).product (List.finRange 22)).filter (fun ij => ij.1 < ij.2)

def census : List Code :=
    List.replicate 3 (-1, 0, 0, 0, 0) ++
    List.replicate 12 (0, 0, 0, 0, 0) ++
    List.replicate 6 (-1, 0, 0, 0, 2) ++
    List.replicate 12 (1, 0, 0, 0, 1) ++
    List.replicate 12 (-1, 0, 0, 0, 1) ++
    List.replicate 24 (1, 0, 0, 1, 0) ++
    List.replicate 24 (-1, 0, 0, 1, 0) ++
    List.replicate 12 (0, 1, 0, 1, 0) ++
    List.replicate 12 (0, -1, 0, 1, 0) ++
    List.replicate 12 (-2, -1, 0, 1, 1) ++
    List.replicate 12 (2, -1, 0, 1, 1) ++
    List.replicate 24 (0, 1, 0, 1, 1) ++
    List.replicate 6 (-2, 0, 1, 2, 0) ++
    List.replicate 12 (0, 0, -1, 2, 0) ++
    List.replicate 12 (1, 2, 0, 2, 0) ++
    List.replicate 12 (1, -2, 0, 2, 0) ++
    List.replicate 24 (-1, 0, 0, 2, 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem census_eq : (pairs.map code).Perm census := by decide +kernel

end T22.Spectrum
