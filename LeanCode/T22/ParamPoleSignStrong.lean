import T22.ParamPoleBernStrong
namespace T22.ForceBern.PoleStrong
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private theorem node : Safe small lo aux :=
  valid_safe small cap.pre (.split 2 (.split 2 (.split 1 (.split 2 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (.split 0 (.split 2 (.split 0 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0))) (.leaf 1 0)) (.leaf 1 0))
      lo aux (by decide +kernel)

theorem sign : Sign box slack negDet :=
  fun x y z hx hy hz h =>
  T22.ForceBern.parts_sound box slack negDet rootX_ok rootY_ok
    (expand_safe pre cap dominance₁ dominance₂ node) x y z
    (by simpa [box] using hx.1) (by simpa [box] using hx.2)
    (by simpa [box] using hy.1) (by simpa [box] using hy.2)
    (by simpa [box] using hz.1) (by simpa [box] using hz.2) h

end T22.ForceBern.PoleStrong
