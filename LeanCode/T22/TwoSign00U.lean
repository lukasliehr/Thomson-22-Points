import T22.TwoBern00U
namespace T22.ForceBern.Marked00U
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private theorem node0 : Safe small (child small 0 0 lo) (child small 0 0 aux) :=
  valid_safe small cap.pre (.split 1 (.leaf 1 0) (.split 1 (.split 1 (.split 0 (.leaf 430180285 3864220247) (.split 1 (.split 0 (.split 1 (.split 0 (.leaf 2696848 359828685) (.leaf 994948072 97196136837)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0))) (.leaf 1 0)) (.leaf 1 0)))
      (child small 0 0 lo) (child small 0 0 aux) (by decide +kernel)

private theorem node10 : Safe small (child small 1 0 (child small 0 1 lo)) (child small 1 0 (child small 0 1 aux)) :=
  valid_safe small cap.pre (.split 0 (.split 0 (.split 1 (.leaf 430180285 3864220247) (.split 0 (.split 1 (.split 0 (.split 1 (.leaf 2696848 359828685) (.leaf 994948072 97196136837)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0))) (.leaf 1 0)) (.leaf 1 0))
      (child small 1 0 (child small 0 1 lo)) (child small 1 0 (child small 0 1 aux)) (by decide +kernel)

private theorem node11 : Safe small (child small 1 1 (child small 0 1 lo)) (child small 1 1 (child small 0 1 aux)) :=
  valid_safe small cap.pre (.split 0 (.split 1 (.split 0 (.split 1 (.leaf 739986837 96480170410588) (.split 1 (.leaf 1021579133 4022255049075) (.leaf 539622532 6966892999559))) (.split 1 (.split 0 (.leaf 1021579133 4022255049075) (.leaf 539622532 6966892999559)) (.split 1 (.split 0 (.leaf 1 0) (.split 0 (.leaf 464642914 233889482611) (.leaf 314345653 61139149451))) (.split 0 (.split 1 (.leaf 1010606694 508713830903) (.leaf 314345653 61139149451)) (.leaf 735317626 1123949917815))))) (.split 1 (.split 0 (.split 0 (.split 1 (.split 0 (.leaf 463663565 100583518672) (.leaf 445973565 33985707347)) (.split 2 (.split 0 (.leaf 771182921 278595922645) (.leaf 889881628 79296103073)) (.leaf 130901905 49013325076))) (.leaf 1 0)) (.leaf 1 0)) (.split 0 (.split 1 (.split 0 (.leaf 656009262 927732466471) (.split 0 (.leaf 493238473 145109746228) (.leaf 586293458 381697153135))) (.split 0 (.leaf 734868847 514186639266) (.split 2 (.leaf 1007522407 6107818374) (.leaf 1009065001 195605524000)))) (.leaf 1 0)))) (.split 1 (.split 0 (.split 1 (.split 1 (.split 0 (.split 1 (.leaf 1006255373 218289108179) (.leaf 445973565 33985707347)) (.split 2 (.split 1 (.leaf 771182921 278595922645) (.leaf 889881628 79296103073)) (.leaf 677363135 253623654524))) (.leaf 1 0)) (.leaf 1 0)) (.split 1 (.split 0 (.split 1 (.leaf 656009262 927732466471) (.split 1 (.leaf 493238473 145109746228) (.leaf 721732853 469872845339))) (.split 1 (.leaf 734868847 514186639266) (.split 2 (.leaf 670298052 4063491521) (.leaf 1009065001 195605524000)))) (.leaf 1 0))) (.leaf 1 0)))
      (child small 1 1 (child small 0 1 lo)) (child small 1 1 (child small 0 1 aux)) (by decide +kernel)

private theorem node1 : Safe small (child small 0 1 lo) (child small 0 1 aux) :=
  split_safe small cap.pre 1 _ _ node10 node11

private theorem node : Safe small lo aux :=
  split_safe small cap.pre 0 _ _ node0 node1

theorem sign : Sign box slack negDet :=
  fun x y z hx hy hz h =>
  T22.ForceBern.parts_sound box slack negDet rootX_ok rootY_ok
    (expand_safe pre cap dominance₁ dominance₂ node) x y z
    (by simpa [box] using hx.1) (by simpa [box] using hx.2)
    (by simpa [box] using hy.1) (by simpa [box] using hy.2)
    (by simpa [box] using hz.1) (by simpa [box] using hz.2) h

end T22.ForceBern.Marked00U
