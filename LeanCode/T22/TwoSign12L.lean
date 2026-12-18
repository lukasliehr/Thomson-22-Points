import T22.TwoBern12L
namespace T22.ForceBern.Marked12L
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private theorem node : Safe small lo aux :=
  valid_safe small cap.pre (.split 0 (.split 1 (.split 0 (.leaf 1 0) (.split 1 (.leaf 1 0) (.leaf 1 0))) (.leaf 1 0)) (.split 1 (.split 1 (.split 0 (.split 1 (.split 0 (.leaf 28410187 14360653023) (.leaf 961177748 450395497723)) (.split 0 (.split 2 (.split 0 (.leaf 1042552437 163903713470) (.leaf 631909106 122299219291)) (.leaf 244615027 49131803146)) (.leaf 625717253 68935307571))) (.leaf 1 0)) (.split 0 (.split 0 (.split 1 (.leaf 1 0) (.split 2 (.split 0 (.split 1 (.split 2 (.split 0 (.leaf 1028150428 49612603539) (.leaf 700420925 47714689504)) (.leaf 908757121 42196114735)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0))) (.leaf 1 0)) (.leaf 1 0))) (.leaf 1 0)))
      lo aux (by decide +kernel)

theorem sign : Sign box slack negDet :=
  fun x y z hx hy hz h =>
  T22.ForceBern.parts_sound box slack negDet rootX_ok rootY_ok
    (expand_safe pre cap dominance₁ dominance₂ node) x y z
    (by simpa [box] using hx.1) (by simpa [box] using hx.2)
    (by simpa [box] using hy.1) (by simpa [box] using hy.2)
    (by simpa [box] using hz.1) (by simpa [box] using hz.2) h

end T22.ForceBern.Marked12L
