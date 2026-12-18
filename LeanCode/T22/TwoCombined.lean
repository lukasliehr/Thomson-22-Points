import T22.TwoGroup
import T22.TwoRaw

/-! Use the six checked degree-15 cubes as coefficients of three
higher-degree expressions, reusing them across all seven domains. -/
namespace T22.Two.Program
open ChartCode (read read_val)
open ForceCross (R)
open ForcePlain
noncomputable section

def combined (k : Kind) : R :=
  grouped k
    (read C435.cfg C435.raw C435.denom)
    (read C475.cfg C475.raw C475.denom)
    (read C515.cfg C515.raw C515.denom)
    (read S435.cfg S435.raw S435.denom)
    (read S475.cfg S475.raw S475.denom)
    (read S515.cfg S515.raw S515.denom)

theorem combination (k : Kind) (x y z : ℝ) :
    (combined k).val x y z = shared k z x y := by
  apply grouped_eq
  · rw [read_val _ _ C435.positive, C435.identity]
  · rw [read_val _ _ C475.positive, C475.identity]
  · rw [read_val _ _ C515.positive, C515.identity]
  · rw [read_val _ _ S435.positive, S435.identity]
  · rw [read_val _ _ S475.positive, S475.identity]
  · rw [read_val _ _ S515.positive, S515.identity]
end
end T22.Two.Program
