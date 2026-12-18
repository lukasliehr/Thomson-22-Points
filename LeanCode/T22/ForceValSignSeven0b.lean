import T22.ForceValBernSeven0b
import T22.ForceBernOrderedBox

/-! The inequality is evaluated in one closed ordering of symmetric variables.
The order is tracked through every reversal of the split coordinates. -/
namespace T22.ForceBern.ValSeven0b
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private theorem node : OrderedSafe false whole small lo aux :=
  full (valid_safe small cap.pre (.split 2 (.split 2 (.split 1 (.split 2 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (.split 0 (.split 2 (.split 0 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0))) (.leaf 1 0)) (.leaf 1 0)) lo aux (by decide +kernel))

theorem ordered : OrderSign false box slack negDet :=
  order_root (by decide +kernel) cap rootX_ok rootY_ok dominance₁ dominance₂ node

end T22.ForceBern.ValSeven0b
