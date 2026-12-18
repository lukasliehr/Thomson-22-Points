import T22.TwoBern01U
namespace T22.ForceBern.Marked01U
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private theorem node0 : Safe small (child small 0 0 lo) (child small 0 0 aux) :=
  valid_safe small cap.pre (.split 1 (.split 0 (.leaf 1 0) (.split 1 (.leaf 1 0) (.leaf 1 0))) (.leaf 1 0))
      (child small 0 0 lo) (child small 0 0 aux) (by decide +kernel)

private theorem node1 : Safe small (child small 0 1 lo) (child small 0 1 aux) :=
  valid_safe small cap.pre (.split 1 (.split 0 (.split 1 (.leaf 1 0) (.split 0 (.leaf 1015802011 1371587355447) (.leaf 349784343 3872703871))) (.split 1 (.split 0 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (.split 0 (.leaf 1 0) (.leaf 1 0)))) (.split 1 (.split 0 (.split 0 (.split 0 (.split 1 (.split 0 (.leaf 864375542 157398197435) (.leaf 333106349 13734645075)) (.split 0 (.leaf 678324003 500904106952) (.split 2 (.leaf 487780591 167678024553) (.leaf 437182481 41985208657)))) (.split 1 (.leaf 1 0) (.split 2 (.split 0 (.leaf 494343972 728475979) (.leaf 670280791 60729952260)) (.leaf 1 0)))) (.leaf 1 0)) (.leaf 1 0)) (.split 0 (.split 1 (.split 0 (.leaf 735967648 1189879421687) (.split 1 (.split 2 (.split 0 (.leaf 528969796 319183573) (.leaf 1033928845 73202801434)) (.split 0 (.leaf 1 0) (.leaf 501942004 12690991625))) (.split 0 (.leaf 634529961 37943705) (.split 0 (.split 2 (.leaf 1017980129 83417116880) (.leaf 314678627 7649439370)) (.leaf 866901382 16414574131))))) (.split 0 (.split 0 (.leaf 79438738 122169854205) (.split 0 (.split 2 (.split 1 (.leaf 805724805 56092107043) (.leaf 956502019 169257183049)) (.leaf 211726136 7219629379)) (.split 2 (.leaf 1065922409 420892797154) (.leaf 129529651 15730455238)))) (.split 0 (.leaf 1 0) (.split 2 (.split 0 (.split 1 (.leaf 549300505 2938286979) (.split 2 (.leaf 1056174929 68808210230) (.leaf 332948866 8209334021))) (.leaf 855492165 7234315702)) (.leaf 1 0))))) (.leaf 1 0))))
      (child small 0 1 lo) (child small 0 1 aux) (by decide +kernel)

private theorem node : Safe small lo aux :=
  split_safe small cap.pre 0 _ _ node0 node1

theorem sign : Sign box slack negDet :=
  fun x y z hx hy hz h =>
  T22.ForceBern.parts_sound box slack negDet rootX_ok rootY_ok
    (expand_safe pre cap dominance₁ dominance₂ node) x y z
    (by simpa [box] using hx.1) (by simpa [box] using hx.2)
    (by simpa [box] using hy.1) (by simpa [box] using hy.2)
    (by simpa [box] using hz.1) (by simpa [box] using hz.2) h

end T22.ForceBern.Marked01U
