import T22.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! Adapted from the T17 Draw sequence for twenty-two points. Oriented triples and a fixed reference ray. -/
noncomputable section
namespace T22.FaceDraw

def vol (a b c : V) :=
  a 0 * (b 1*c 2 - b 2*c 1) + a 1 * (b 2*c 0 - b 0*c 2) +
  a 2 * (b 0*c 1 - b 1*c 0)

def apex : V := !₂[0,0,1]

theorem vol_cycle (x y z : V) : vol x y z = vol y z x := by unfold vol; ring
theorem vol_swap (x y z : V) : vol x y z = -vol x z y := by unfold vol; ring

theorem volume_relation (x y a b : V) :
    vol x a b • y - vol y a b • x = vol b x y • a - vol a x y • b := by
  ext i
  fin_cases i <;> simp [vol] <;> ring

theorem pluecker (o x y a b : V) :
    vol o x b * vol o a y - vol o a x * vol o y b - vol o a b * vol o x y = 0 := by
  unfold vol
  ring

theorem dual₁ (o x y a b : V) :
    vol o a x * vol y a b - vol o a y * vol x a b - vol a x y * vol o a b = 0 := by
  unfold vol
  ring

theorem dual₂ (o x y a b : V) :
    vol o y b * vol x a b - vol o x b * vol y a b - vol b x y * vol o a b = 0 := by
  unfold vol
  ring

theorem dual₃ (o x y a b : V) :
    vol o x b * vol a x y + vol o a x * vol b x y + vol o x y * vol x a b = 0 := by
  unfold vol
  ring

theorem dual₄ (o x y a b : V) :
    vol o y b * vol a x y + vol o a y * vol b x y + vol o x y * vol y a b = 0 := by
  unfold vol
  ring

theorem tangent_relation (o x a b c : V) :
    vol o x a * vol x b c - vol o x b * vol x a c + vol o x c * vol x a b = 0 := by
  unfold vol
  ring

end T22.FaceDraw
