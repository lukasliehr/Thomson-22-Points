import T22.ParamPoleBernOutside
namespace T22.ForceBern.PoleOutside
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private theorem node00000 : Safe small (child small 2 0 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo))))) (child small 2 0 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux))))) :=
  valid_safe small cap.pre (.leaf 1 0)
      (child small 2 0 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo))))) (child small 2 0 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux))))) (by decide +kernel)

private theorem node000010000 : Safe small (child small 0 0 (child small 1 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))))) (child small 0 0 (child small 1 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))))) :=
  valid_safe small cap.pre (.split 2 (.split 0 (.split 1 (.leaf 888499247 21082514) (.split 2 (.leaf 658757993 17280697) (.leaf 711098391 9098297))) (.split 1 (.split 2 (.leaf 658757993 17280697) (.leaf 711098391 9098297)) (.leaf 473652358 5284085))) (.split 1 (.split 0 (.split 2 (.leaf 1 0) (.leaf 118487345 1102301)) (.leaf 591729929 153838)) (.leaf 591729929 153838)))
      (child small 0 0 (child small 1 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))))) (child small 0 0 (child small 1 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))))) (by decide +kernel)

private theorem node000010001 : Safe small (child small 0 1 (child small 1 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))))) (child small 0 1 (child small 1 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))))) :=
  valid_safe small cap.pre (.split 2 (.split 1 (.split 2 (.split 1 (.split 0 (.leaf 1051365361 11081702) (.leaf 638895215 10665944)) (.leaf 511190799 5236865)) (.leaf 595924251 3838982)) (.leaf 1 0)) (.leaf 1 0))
      (child small 0 1 (child small 1 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))))) (child small 0 1 (child small 1 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))))) (by decide +kernel)

private theorem node00001000 : Safe small (child small 1 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 1 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) :=
  split_safe small cap.pre 0 _ _ node000010000 node000010001

private theorem node00001001 : Safe small (child small 1 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 1 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) :=
  valid_safe small cap.pre (.split 0 (.split 2 (.split 0 (.split 2 (.split 0 (.split 1 (.leaf 1051365361 11081702) (.leaf 425365741 7101207)) (.leaf 511190799 5236865)) (.leaf 595924251 3838982)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0))
      (child small 1 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 1 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) (by decide +kernel)

private theorem node0000100 : Safe small (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))) (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))) :=
  split_safe small cap.pre 1 _ _ node00001000 node00001001

private theorem node0000101 : Safe small (child small 1 1 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))) (child small 1 1 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))) :=
  valid_safe small cap.pre (.leaf 1 0)
      (child small 1 1 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))) (child small 1 1 (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))) (by decide +kernel)

private theorem node000010 : Safe small (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))) (child small 0 0 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))) :=
  split_safe small cap.pre 1 _ _ node0000100 node0000101

private theorem node000011 : Safe small (child small 0 1 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))) (child small 0 1 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))) :=
  valid_safe small cap.pre (.leaf 1 0)
      (child small 0 1 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))) (child small 0 1 (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))) (by decide +kernel)

private theorem node00001 : Safe small (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo))))) (child small 2 1 (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux))))) :=
  split_safe small cap.pre 0 _ _ node000010 node000011

private theorem node0000 : Safe small (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 lo)))) (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 0 aux)))) :=
  split_safe small cap.pre 2 _ _ node00000 node00001

private theorem node0001000 : Safe small (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))) (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))) :=
  valid_safe small cap.pre (.leaf 325153264 37506207)
      (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))) (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))) (by decide +kernel)

private theorem node00010010 : Safe small (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) :=
  valid_safe small cap.pre (.split 1 (.split 2 (.leaf 736757417 30244092) (.leaf 493569620 37367241)) (.split 2 (.split 0 (.split 2 (.leaf 69491865 1371646) (.leaf 737622605 27818858)) (.split 2 (.leaf 213131720 2977417) (.leaf 980752817 20406438))) (.leaf 1070903774 56944751)))
      (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) (by decide +kernel)

private theorem node00010011 : Safe small (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) :=
  valid_safe small cap.pre (.split 1 (.split 2 (.split 1 (.split 2 (.leaf 69491865 1371646) (.leaf 737622605 27818858)) (.split 2 (.leaf 1068083967 14920967) (.leaf 980752817 20406438))) (.leaf 1070903774 56944751)) (.split 2 (.leaf 1002227089 12466437) (.split 1 (.split 0 (.leaf 547211423 8717281) (.leaf 507662709 10853591)) (.leaf 117920807 2802289))))
      (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) (by decide +kernel)

private theorem node0001001 : Safe small (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))) (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))) :=
  split_safe small cap.pre 0 _ _ node00010010 node00010011

private theorem node000100 : Safe small (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))) (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))) :=
  split_safe small cap.pre 2 _ _ node0001000 node0001001

private theorem node00010100 : Safe small (child small 2 0 (child small 0 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 2 0 (child small 0 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) :=
  valid_safe small cap.pre (.split 1 (.split 1 (.split 0 (.leaf 1039276322 15986877) (.leaf 593264566 5926017)) (.leaf 217565423 4252085)) (.leaf 633967452 32483773))
      (child small 2 0 (child small 0 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 2 0 (child small 0 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) (by decide +kernel)

private theorem node00010101 : Safe small (child small 2 1 (child small 0 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 2 1 (child small 0 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) :=
  valid_safe small cap.pre (.split 1 (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.leaf 271688075 1751656) (.leaf 822932723 10002344)) (.leaf 649627605 4335569))) (.split 2 (.split 0 (.split 2 (.leaf 843721279 8832566) (.split 1 (.leaf 1060959563 19596560) (.leaf 986674671 11327060))) (.leaf 203711664 1232069)) (.split 0 (.split 1 (.leaf 1060570459 37076575) (.leaf 842833174 16383987)) (.split 1 (.leaf 904744941 18827171) (.leaf 1042805859 14893660)))))
      (child small 2 1 (child small 0 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 2 1 (child small 0 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) (by decide +kernel)

private theorem node0001010 : Safe small (child small 0 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))) (child small 0 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))) :=
  split_safe small cap.pre 2 _ _ node00010100 node00010101

private theorem node0001011 : Safe small (child small 0 1 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))) (child small 0 1 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))) :=
  valid_safe small cap.pre (.split 2 (.split 1 (.split 1 (.split 2 (.leaf 1037978575 10277419) (.leaf 1030470583 6834220)) (.split 2 (.leaf 382511247 7746032) (.leaf 947496952 10349213))) (.split 2 (.leaf 896533533 33053381) (.split 1 (.leaf 526452268 11823387) (.leaf 66720319 1050582)))) (.split 1 (.leaf 1 0) (.split 2 (.leaf 1 0) (.split 1 (.leaf 390949591 5544365) (.leaf 961831603 8727439)))))
      (child small 0 1 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))) (child small 0 1 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))) (by decide +kernel)

private theorem node000101 : Safe small (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))) (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))) :=
  split_safe small cap.pre 0 _ _ node0001010 node0001011

private theorem node00010 : Safe small (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo))))) (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux))))) :=
  split_safe small cap.pre 1 _ _ node000100 node000101

private theorem node00011000 : Safe small (child small 2 0 (child small 1 0 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 2 0 (child small 1 0 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) :=
  valid_safe small cap.pre (.split 0 (.split 0 (.split 1 (.leaf 407032547 6261260) (.leaf 958169181 9570986)) (.leaf 217565423 4252085)) (.leaf 633967452 32483773))
      (child small 2 0 (child small 1 0 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 2 0 (child small 1 0 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) (by decide +kernel)

private theorem node00011001 : Safe small (child small 2 1 (child small 1 0 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 2 1 (child small 1 0 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) :=
  valid_safe small cap.pre (.split 0 (.split 2 (.leaf 1 0) (.split 1 (.split 0 (.leaf 271688075 1751656) (.leaf 822932723 10002344)) (.leaf 649627605 4335569))) (.split 2 (.split 1 (.split 2 (.leaf 843721279 8832566) (.split 0 (.leaf 1060959563 19596560) (.leaf 986674671 11327060))) (.leaf 203711664 1232069)) (.split 1 (.split 0 (.leaf 1060570459 37076575) (.leaf 842833174 16383987)) (.split 0 (.leaf 694811998 14458599) (.leaf 1042805859 14893660)))))
      (child small 2 1 (child small 1 0 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))))) (child small 2 1 (child small 1 0 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))))) (by decide +kernel)

private theorem node0001100 : Safe small (child small 1 0 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))) (child small 1 0 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))) :=
  split_safe small cap.pre 2 _ _ node00011000 node00011001

private theorem node0001101 : Safe small (child small 1 1 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))) (child small 1 1 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))) :=
  valid_safe small cap.pre (.split 2 (.split 0 (.split 0 (.split 2 (.leaf 1037978575 10277419) (.leaf 1030470583 6834220)) (.split 2 (.leaf 382511247 7746032) (.leaf 947496952 10349213))) (.split 2 (.leaf 896533533 33053381) (.split 0 (.leaf 526452268 11823387) (.leaf 66720319 1050582)))) (.split 0 (.leaf 1 0) (.split 2 (.leaf 1 0) (.split 0 (.leaf 954051710 13530161) (.leaf 1053296449 9557370)))))
      (child small 1 1 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo))))))) (child small 1 1 (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux))))))) (by decide +kernel)

private theorem node000110 : Safe small (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))) (child small 1 0 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))) :=
  split_safe small cap.pre 1 _ _ node0001100 node0001101

private theorem node000111 : Safe small (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))) (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))) :=
  valid_safe small cap.pre (.split 2 (.split 0 (.split 1 (.leaf 1 0) (.split 0 (.leaf 625850614 3430917) (.leaf 979309654 8502343))) (.split 1 (.split 1 (.leaf 625850614 3430917) (.leaf 979309654 8502343)) (.split 2 (.split 0 (.leaf 997150093 24438833) (.leaf 820926363 11939926)) (.split 1 (.leaf 1053760967 13774751) (.leaf 1065791360 9712127))))) (.leaf 1 0))
      (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))))) (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))))) (by decide +kernel)

private theorem node00011 : Safe small (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo))))) (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux))))) :=
  split_safe small cap.pre 1 _ _ node000110 node000111

private theorem node0001 : Safe small (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 lo)))) (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 0 aux)))) :=
  split_safe small cap.pre 0 _ _ node00010 node00011

private theorem node000 : Safe small (child small 1 0 (child small 0 0 (child small 2 0 lo))) (child small 1 0 (child small 0 0 (child small 2 0 aux))) :=
  split_safe small cap.pre 2 _ _ node0000 node0001

private theorem node001 : Safe small (child small 1 1 (child small 0 0 (child small 2 0 lo))) (child small 1 1 (child small 0 0 (child small 2 0 aux))) :=
  valid_safe small cap.pre (.split 1 (.split 2 (.leaf 1 0) (.leaf 1 0)) (.split 2 (.leaf 1 0) (.split 0 (.split 2 (.split 1 (.split 0 (.split 1 (.split 0 (.leaf 673590977 4143597) (.leaf 303211665 1578823)) (.leaf 61676287 104182)) (.split 1 (.leaf 41497559 201824) (.leaf 1016538027 1634069))) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0))))
      (child small 1 1 (child small 0 0 (child small 2 0 lo))) (child small 1 1 (child small 0 0 (child small 2 0 aux))) (by decide +kernel)

private theorem node00 : Safe small (child small 0 0 (child small 2 0 lo)) (child small 0 0 (child small 2 0 aux)) :=
  split_safe small cap.pre 1 _ _ node000 node001

private theorem node01 : Safe small (child small 0 1 (child small 2 0 lo)) (child small 0 1 (child small 2 0 aux)) :=
  valid_safe small cap.pre (.split 1 (.split 0 (.split 2 (.leaf 1 0) (.leaf 1 0)) (.split 2 (.leaf 1 0) (.split 1 (.split 2 (.split 0 (.split 1 (.split 0 (.split 1 (.leaf 673590977 4143597) (.leaf 303211665 1578823)) (.leaf 61676287 104182)) (.split 0 (.leaf 41497559 201824) (.leaf 1016538027 1634069))) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)))) (.leaf 1 0))
      (child small 0 1 (child small 2 0 lo)) (child small 0 1 (child small 2 0 aux)) (by decide +kernel)

private theorem node0 : Safe small (child small 2 0 lo) (child small 2 0 aux) :=
  split_safe small cap.pre 0 _ _ node00 node01

private theorem node10 : Safe small (child small 2 0 (child small 2 1 lo)) (child small 2 0 (child small 2 1 aux)) :=
  valid_safe small cap.pre (.split 0 (.leaf 967737966 138250967) (.split 1 (.leaf 1 0) (.leaf 1006860857 2841434)))
      (child small 2 0 (child small 2 1 lo)) (child small 2 0 (child small 2 1 aux)) (by decide +kernel)

private theorem node1100 : Safe small (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 1 lo)))) (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 1 aux)))) :=
  valid_safe small cap.pre (.split 0 (.leaf 1069367717 156895597) (.split 1 (.leaf 203506327 12137636) (.split 2 (.split 0 (.split 1 (.leaf 1030756744 5877747) (.leaf 935301509 12752807)) (.split 1 (.leaf 935301509 12752807) (.leaf 212225189 5954595))) (.leaf 493079164 13804289))))
      (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 1 lo)))) (child small 1 0 (child small 0 0 (child small 2 1 (child small 2 1 aux)))) (by decide +kernel)

private theorem node1101 : Safe small (child small 1 1 (child small 0 0 (child small 2 1 (child small 2 1 lo)))) (child small 1 1 (child small 0 0 (child small 2 1 (child small 2 1 aux)))) :=
  valid_safe small cap.pre (.split 1 (.leaf 1 0) (.split 2 (.split 0 (.split 1 (.leaf 835151285 6123111) (.leaf 1 0)) (.split 1 (.split 0 (.leaf 916794989 508149) (.leaf 56796413 227401)) (.leaf 1 0))) (.leaf 540142378 3361881)))
      (child small 1 1 (child small 0 0 (child small 2 1 (child small 2 1 lo)))) (child small 1 1 (child small 0 0 (child small 2 1 (child small 2 1 aux)))) (by decide +kernel)

private theorem node110 : Safe small (child small 0 0 (child small 2 1 (child small 2 1 lo))) (child small 0 0 (child small 2 1 (child small 2 1 aux))) :=
  split_safe small cap.pre 1 _ _ node1100 node1101

private theorem node111 : Safe small (child small 0 1 (child small 2 1 (child small 2 1 lo))) (child small 0 1 (child small 2 1 (child small 2 1 aux))) :=
  valid_safe small cap.pre (.split 1 (.split 0 (.leaf 1 0) (.split 2 (.split 1 (.split 0 (.leaf 835151285 6123111) (.leaf 1 0)) (.split 0 (.split 1 (.leaf 916794989 508149) (.leaf 56796413 227401)) (.leaf 1 0))) (.leaf 1068208403 6648598))) (.split 0 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.split 1 (.leaf 1 0) (.leaf 156487979 44391))))
      (child small 0 1 (child small 2 1 (child small 2 1 lo))) (child small 0 1 (child small 2 1 (child small 2 1 aux))) (by decide +kernel)

private theorem node11 : Safe small (child small 2 1 (child small 2 1 lo)) (child small 2 1 (child small 2 1 aux)) :=
  split_safe small cap.pre 0 _ _ node110 node111

private theorem node1 : Safe small (child small 2 1 lo) (child small 2 1 aux) :=
  split_safe small cap.pre 2 _ _ node10 node11

private theorem node : Safe small lo aux :=
  split_safe small cap.pre 2 _ _ node0 node1

theorem sign : Sign box slack negDet :=
  fun x y z hx hy hz h =>
  T22.ForceBern.parts_sound box slack negDet rootX_ok rootY_ok
    (expand_safe pre cap dominance₁ dominance₂ node) x y z
    (by simpa [box] using hx.1) (by simpa [box] using hx.2)
    (by simpa [box] using hy.1) (by simpa [box] using hy.2)
    (by simpa [box] using hz.1) (by simpa [box] using hz.2) h

end T22.ForceBern.PoleOutside
