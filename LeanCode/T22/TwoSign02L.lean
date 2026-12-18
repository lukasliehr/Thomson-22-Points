import T22.TwoBern02L
namespace T22.ForceBern.Marked02L
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private theorem node00 : Safe small (child small 1 0 (child small 0 0 lo)) (child small 1 0 (child small 0 0 aux)) :=
  valid_safe small cap.pre (.split 0 (.split 1 (.split 0 (.split 0 (.split 1 (.leaf 1070385736 227197729303) (.split 1 (.split 2 (.leaf 678550944 48831290185) (.leaf 962924113 122944616961)) (.leaf 813663325 157863393777))) (.leaf 966387823 61764057861)) (.leaf 268370767 7163976754590)) (.split 0 (.split 1 (.split 2 (.leaf 1 0) (.leaf 1 0)) (.split 0 (.split 2 (.split 1 (.leaf 662640451 30868321615) (.leaf 1 0)) (.leaf 665896334 31483375317)) (.split 2 (.leaf 1 0) (.leaf 364503255 1773770051)))) (.split 2 (.split 0 (.leaf 977041223 2875793878594) (.leaf 1 0)) (.leaf 1 0)))) (.leaf 686803618 298486412356061))
      (child small 1 0 (child small 0 0 lo)) (child small 1 0 (child small 0 0 aux)) (by decide +kernel)

private theorem node010 : Safe small (child small 0 0 (child small 1 1 (child small 0 0 lo))) (child small 0 0 (child small 1 1 (child small 0 0 aux))) :=
  valid_safe small cap.pre (.split 0 (.leaf 1 0) (.split 1 (.leaf 1 0) (.split 0 (.split 2 (.split 1 (.split 0 (.leaf 735453531 152624797541) (.leaf 1 0)) (.split 0 (.leaf 636367271 47574937728) (.leaf 1 0))) (.leaf 1 0)) (.leaf 1 0))))
      (child small 0 0 (child small 1 1 (child small 0 0 lo))) (child small 0 0 (child small 1 1 (child small 0 0 aux))) (by decide +kernel)

private theorem node0110 : Safe small (child small 1 0 (child small 0 1 (child small 1 1 (child small 0 0 lo)))) (child small 1 0 (child small 0 1 (child small 1 1 (child small 0 0 aux)))) :=
  valid_safe small cap.pre (.split 0 (.split 0 (.split 2 (.leaf 316021857 323474967056) (.split 1 (.split 0 (.leaf 965082068 767195153315) (.split 1 (.leaf 601064814 239393179985) (.leaf 1026967245 730953233846))) (.leaf 1058956759 1132645941491))) (.split 1 (.split 2 (.split 0 (.split 2 (.leaf 867353829 465374853116) (.leaf 981563659 320685963297)) (.leaf 125089222 76519716733)) (.split 0 (.leaf 517439102 87074092121) (.split 2 (.leaf 1063452667 249892102179) (.leaf 729650659 257747967421)))) (.split 2 (.leaf 579364004 593668095631) (.split 1 (.leaf 407199953 261681765476) (.split 0 (.split 2 (.leaf 152843157 35198679389) (.leaf 394007641 177088353404)) (.leaf 202789733 135512886200)))))) (.split 1 (.split 0 (.leaf 1 0) (.split 2 (.split 0 (.split 2 (.leaf 507686768 159575378323) (.leaf 728915617 121229584992)) (.leaf 27299221 2409392156)) (.leaf 1 0))) (.split 0 (.split 2 (.split 0 (.leaf 1 0) (.split 2 (.leaf 883575619 192138084626) (.leaf 135006332 4950181265))) (.leaf 1 0)) (.split 2 (.split 1 (.split 0 (.leaf 237505263 175778017460) (.leaf 299754913 115656366189)) (.split 0 (.leaf 676068311 304861014247) (.leaf 254199660 61786409791))) (.split 0 (.split 2 (.leaf 990323399 138334324939) (.leaf 1045990385 261886285424)) (.leaf 479039100 42238799539))))))
      (child small 1 0 (child small 0 1 (child small 1 1 (child small 0 0 lo)))) (child small 1 0 (child small 0 1 (child small 1 1 (child small 0 0 aux)))) (by decide +kernel)

private theorem node0111 : Safe small (child small 1 1 (child small 0 1 (child small 1 1 (child small 0 0 lo)))) (child small 1 1 (child small 0 1 (child small 1 1 (child small 0 0 aux)))) :=
  valid_safe small cap.pre (.split 0 (.leaf 249362713 1690173018289) (.split 1 (.split 2 (.leaf 374129235 1200798214729) (.split 0 (.split 0 (.leaf 948108795 86013426259) (.leaf 1041212231 402332349246)) (.leaf 872147143 1303406145172))) (.split 2 (.split 0 (.split 0 (.split 2 (.leaf 38340141 10231144946) (.leaf 479001638 55808345551)) (.split 1 (.leaf 294875474 93888196787) (.leaf 353990707 201188873822))) (.leaf 115889578 152800300015)) (.split 0 (.split 0 (.leaf 1 0) (.split 2 (.leaf 1 0) (.leaf 1026598835 139580725879))) (.split 0 (.leaf 270199477 147706227596) (.split 2 (.leaf 504994741 87205155749) (.leaf 331800023 116578085512)))))))
      (child small 1 1 (child small 0 1 (child small 1 1 (child small 0 0 lo)))) (child small 1 1 (child small 0 1 (child small 1 1 (child small 0 0 aux)))) (by decide +kernel)

private theorem node011 : Safe small (child small 0 1 (child small 1 1 (child small 0 0 lo))) (child small 0 1 (child small 1 1 (child small 0 0 aux))) :=
  split_safe small cap.pre 1 _ _ node0110 node0111

private theorem node01 : Safe small (child small 1 1 (child small 0 0 lo)) (child small 1 1 (child small 0 0 aux)) :=
  split_safe small cap.pre 0 _ _ node010 node011

private theorem node0 : Safe small (child small 0 0 lo) (child small 0 0 aux) :=
  split_safe small cap.pre 1 _ _ node00 node01

private theorem node1 : Safe small (child small 0 1 lo) (child small 0 1 aux) :=
  valid_safe small cap.pre (.leaf 423437133 639057576998878)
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

end T22.ForceBern.Marked02L
