import T22.ForceCrossBernSSD

namespace T22.ForceBern.CrossSSD
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private theorem node0 : Safe small (child small 0 0 lo) (child small 0 0 aux) :=
  valid_safe small cap.pre (.split 1 (.split 0 (.split 1 (.split 1 (.leaf 1 0) (.split 0 (.leaf 1 0) (.split 0 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.split 1 (.leaf 1 0) (.leaf 1 0))))) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0))
      (child small 0 0 lo) (child small 0 0 aux) (by decide +kernel)

private theorem node1 : Safe small (child small 0 1 lo) (child small 0 1 aux) :=
  valid_safe small cap.pre (.split 1 (.leaf 1 0) (.leaf 1 0))
      (child small 0 1 lo) (child small 0 1 aux) (by decide +kernel)

private theorem node : Safe small lo aux :=
  split_safe small cap.pre 0 _ _ node0 node1

theorem sign (x y z : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (h : pEval box negDet x y z ≤ 0) : 0 ≤ pEval box slack x y z :=
  T22.ForceBern.parts_sound box slack negDet rootX_ok rootY_ok
    (expand_safe pre cap dominance₁ dominance₂ node) x y z
    (by simpa [box] using hx.1) (by simpa [box] using hx.2)
    (by simpa [box] using hy.1) (by simpa [box] using hy.2)
    (by simpa [box] using hz.1) (by simpa [box] using hz.2) h

theorem gram_valid : GramValid box slack ⟨481,795⟩ ⟨481,795⟩ ⟨470,720⟩ :=
  Sign.on_gram sign cone_ok

end T22.ForceBern.CrossSSD
