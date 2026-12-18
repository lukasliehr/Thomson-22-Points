import T22.TwoBern00L
namespace T22.ForceBern.Marked00L
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private theorem node : Safe small lo aux :=
  valid_safe small cap.pre (.split 0 (.split 1 (.leaf 1 0) (.split 1 (.split 1 (.leaf 371882581 6879394838) (.leaf 1 0)) (.leaf 1 0))) (.split 1 (.split 0 (.split 0 (.leaf 371882581 6879394838) (.leaf 1 0)) (.leaf 1 0)) (.split 0 (.split 1 (.split 0 (.split 1 (.leaf 1022691317 134655271296043) (.split 1 (.leaf 931519253 2380489253299) (.leaf 441539715 5202593484526))) (.split 1 (.split 0 (.leaf 931519253 2380489253299) (.leaf 441539715 5202593484526)) (.split 1 (.leaf 1 0) (.split 0 (.leaf 1 0) (.leaf 256025191 56350303584))))) (.split 1 (.leaf 1 0) (.split 0 (.split 1 (.leaf 569954091 45146118044) (.leaf 1 0)) (.leaf 1 0)))) (.split 1 (.split 0 (.leaf 1 0) (.split 1 (.split 0 (.leaf 569954091 45146118044) (.leaf 1 0)) (.leaf 1 0))) (.leaf 1 0)))))
      lo aux (by decide +kernel)

theorem sign : Sign box slack negDet :=
  fun x y z hx hy hz h =>
  T22.ForceBern.parts_sound box slack negDet rootX_ok rootY_ok
    (expand_safe pre cap dominance₁ dominance₂ node) x y z
    (by simpa [box] using hx.1) (by simpa [box] using hx.2)
    (by simpa [box] using hy.1) (by simpa [box] using hy.2)
    (by simpa [box] using hz.1) (by simpa [box] using hz.2) h

end T22.ForceBern.Marked00L
