import T22.LocalDefs
import T22.Stationary

/-! Quadratic and cubic forms in the local certificate. -/
noncomputable section
namespace T22.Local
open scoped RealInnerProductSpace

def Chords (X : Config) : Prop := ∀ {i j}, i < j → 54/100 ≤ ‖X i-X j‖^2

def sizeSq (d : Config) : ℝ := ∑ i, ‖d i‖^2

def qpair (X d : Config) (i j : Fin 22) : ℝ :=
  let b := ‖X i-X j‖⁻¹
  let L := ⟪X i,d j⟫ + ⟪X j,d i⟫
  b^3 * (⟪d i,d j⟫ - ⟪X i,X j⟫/2 * (‖d i‖^2 + ‖d j‖^2)) + 3/2*b^5*L^2

def cpair (X d : Config) (i j : Fin 22) : ℝ :=
  let b := ‖X i-X j‖⁻¹
  let L := ⟪X i,d j⟫ + ⟪X j,d i⟫
  3*b^5*L*⟪d i,d j⟫ + 5/2*b^7*L^3

def quadratic (X d : Config) : ℝ := ∑ i, ∑ j, if i < j then qpair X d i j else 0

def cubic (X d : Config) : ℝ := ∑ i, ∑ j, if i < j then cpair X d i j else 0

def radialPart (X d : Config) : Config := fun i => ⟪X i,d i⟫ • X i

def tangent (X d : Config) : Config := d - radialPart X d

def rotational (X d : Config) : ℝ :=
  ∑ k : Fin 3, ∑ l : Fin 3, if k < l then
    ((∑ i, d i k * X i l) - ∑ i, d i l * X i k)^2 else 0

def modified (X d : Config) : ℝ :=
  quadratic X (tangent X d) + 32 * (∑ i, ⟪X i,d i⟫^2) +
    10 * rotational X d - 15/1000 * sizeSq d

/-- Application of the radial lifting matrix `Uᵀ`. -/
def liftRadial (X : Config) (v : Fin 22 → ℝ) : Config := fun i => v i • X i

/-- The mixed quadratic term written using polarization. This is homogeneous of
degree three. The extra terms cancel the pure quadratic and quartic terms. -/
def corrected (X d : Config) : ℝ :=
  let h := liftRadial X (fun i => -‖d i‖^2/2)
  let j := tangent X d
  cubic X d + (quadratic X (j + h) - quadratic X j - quadratic X h)

end T22.Local
