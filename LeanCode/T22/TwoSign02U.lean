import T22.TwoBern02U
namespace T22.ForceBern.Marked02U
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private theorem node000000 : Safe small (child small 2 0 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo)))))) (child small 2 0 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux)))))) :=
  valid_safe small cap.pre (.split 0 (.split 1 (.leaf 531914023 3519621206050) (.split 1 (.split 2 (.leaf 1062816423 1938759125072) (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 621819935 73238153481) (.leaf 901587315 194548331536)) (.leaf 990856313 304946429429)) (.leaf 13441256 5790289505)) (.leaf 456898811 289512246671)) (.leaf 794617290 859660529461))) (.leaf 509798488 1562806393919))) (.leaf 327753029 4521905564090))
      (child small 2 0 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo)))))) (child small 2 0 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux)))))) (by decide +kernel)

private theorem node00000100 : Safe small (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo)))))))) (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux)))))))) :=
  valid_safe small cap.pre (.leaf 955876336 2461353148185)
      (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo)))))))) (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux)))))))) (by decide +kernel)

private theorem node000001010 : Safe small (child small 2 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))))))) (child small 2 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))))))) :=
  valid_safe small cap.pre (.split 1 (.split 0 (.split 1 (.leaf 442357556 11807376485) (.split 2 (.split 0 (.leaf 1 0) (.split 1 (.leaf 324600731 20122257613) (.leaf 249026906 302456729))) (.split 0 (.split 1 (.split 2 (.leaf 984080965 70175765487) (.leaf 1073177887 50716534475)) (.leaf 984330329 4958948695)) (.split 1 (.leaf 980484413 114844356132) (.leaf 442729805 33626103267))))) (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 532378455 29547883109) (.leaf 1062479361 101805135460)) (.leaf 332097930 11748998429)) (.split 0 (.leaf 257465481 38657517257) (.split 1 (.leaf 491955429 27419550010) (.leaf 147218788 13908478083)))) (.split 2 (.split 0 (.leaf 933923107 207045574076) (.split 1 (.leaf 993319569 122506279175) (.leaf 240888444 18217764385))) (.leaf 95935516 26044740811)))) (.split 0 (.split 2 (.split 1 (.split 0 (.leaf 722086291 96447076692) (.leaf 793846279 194091046562)) (.split 0 (.split 1 (.leaf 564316281 28257180478) (.split 2 (.leaf 908008963 55813161634) (.leaf 878671317 77529358768))) (.split 1 (.leaf 991491747 90283811392) (.leaf 378179796 64972074407)))) (.split 1 (.leaf 820147022 289981575087) (.split 0 (.split 1 (.split 2 (.leaf 785543801 95682242170) (.leaf 672751187 52963454438)) (.leaf 394847762 71988600705)) (.leaf 404482707 102632952809)))) (.leaf 239726580 147556513001)))
      (child small 2 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))))))) (child small 2 0 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))))))) (by decide +kernel)

private theorem node000001011 : Safe small (child small 2 1 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))))))) (child small 2 1 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))))))) :=
  valid_safe small cap.pre (.split 1 (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 240501232 13360822197) (.leaf 413743143 38181940846)) (.leaf 302340275 42910132957)) (.split 0 (.leaf 1059733465 39452321154) (.split 1 (.leaf 438286407 24380557064) (.leaf 901858258 84213857027)))) (.split 2 (.split 0 (.leaf 999394916 186993125277) (.leaf 716509089 244045005383)) (.split 0 (.split 1 (.leaf 1060819432 119810194407) (.split 2 (.leaf 109688845 6841832174) (.leaf 969063374 87057680781))) (.leaf 241081276 49799037729)))) (.split 1 (.split 2 (.leaf 1059223926 440497652299) (.split 0 (.leaf 914562396 269539103377) (.leaf 1053445212 153290616827))) (.leaf 602610518 367322154873))) (.leaf 548327520 613131484643))
      (child small 2 1 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))))))) (child small 2 1 (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))))))) (by decide +kernel)

private theorem node00000101 : Safe small (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo)))))))) (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux)))))))) :=
  split_safe small cap.pre 2 _ _ node000001010 node000001011

private theorem node0000010 : Safe small (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))))) (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))))) :=
  split_safe small cap.pre 1 _ _ node00000100 node00000101

private theorem node0000011 : Safe small (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))))) (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))))) :=
  valid_safe small cap.pre (.split 1 (.leaf 564863361 3244292821459) (.split 2 (.split 1 (.split 0 (.leaf 199923596 190117800825) (.split 1 (.split 2 (.leaf 943849308 174098650027) (.leaf 664638841 260157181484)) (.leaf 1007755729 572338892530))) (.leaf 333479049 537245087455)) (.leaf 598447804 1654054818247)))
      (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))))) (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))))) (by decide +kernel)

private theorem node000001 : Safe small (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo)))))) (child small 2 1 (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux)))))) :=
  split_safe small cap.pre 0 _ _ node0000010 node0000011

private theorem node00000 : Safe small (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))) (child small 1 0 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))) :=
  split_safe small cap.pre 2 _ _ node000000 node000001

private theorem node000010 : Safe small (child small 1 0 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo)))))) (child small 1 0 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux)))))) :=
  valid_safe small cap.pre (.split 2 (.split 0 (.leaf 462880561 5571871209) (.split 1 (.split 0 (.split 2 (.split 1 (.leaf 1 0) (.leaf 870915307 65948375499)) (.leaf 1 0)) (.leaf 1 0)) (.split 2 (.split 0 (.leaf 639907306 257223499231) (.split 1 (.split 2 (.leaf 443953675 104414649129) (.leaf 207501461 22130532023)) (.leaf 433627216 19391139701))) (.split 0 (.split 1 (.leaf 15974249 2455197705) (.leaf 308175519 14937119308)) (.leaf 387779071 4424075457))))) (.leaf 963267804 12098706127))
      (child small 1 0 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo)))))) (child small 1 0 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux)))))) (by decide +kernel)

private theorem node0000110 : Safe small (child small 2 0 (child small 1 1 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))))) (child small 2 0 (child small 1 1 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))))) :=
  valid_safe small cap.pre (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 158599239 84611143472) (.split 2 (.leaf 949929728 239972021523) (.split 0 (.leaf 1033156347 89427235087) (.leaf 1052275846 221584342331)))) (.leaf 1046013637 998201167814)) (.split 0 (.split 1 (.split 2 (.split 0 (.leaf 952072691 56293033112) (.leaf 801973322 91963972315)) (.split 0 (.split 1 (.leaf 273688602 46966076231) (.leaf 937414981 83145896394)) (.leaf 271070736 71378700545))) (.split 2 (.leaf 1 0) (.split 0 (.leaf 1 0) (.leaf 827337983 72745961793)))) (.split 1 (.leaf 117883371 61269259409) (.split 2 (.split 0 (.leaf 202630781 41254975954) (.leaf 1064095301 94926129979)) (.leaf 894213874 252019275453))))) (.split 2 (.split 0 (.split 1 (.leaf 1 0) (.split 2 (.split 0 (.leaf 1073213774 56925583663) (.leaf 1004721101 149687345912)) (.leaf 1064396293 43369202526))) (.split 1 (.split 2 (.leaf 897608531 125640035072) (.leaf 999868961 64581720184)) (.split 2 (.leaf 425864549 165703422541) (.leaf 980452671 187420669864)))) (.split 0 (.leaf 1 0) (.split 1 (.leaf 1 0) (.split 2 (.leaf 963486193 39908946365) (.split 0 (.leaf 320192231 46482950823) (.leaf 891744421 38617163467))))))) (.split 1 (.leaf 915336232 2350220341997) (.split 2 (.leaf 885601687 1178120720612) (.split 0 (.leaf 752806289 553065587121) (.split 1 (.split 2 (.leaf 917683909 61977820300) (.leaf 876561465 131309815037)) (.split 2 (.leaf 356509476 73442332549) (.leaf 939246481 355514852765)))))))
      (child small 2 0 (child small 1 1 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))))) (child small 2 0 (child small 1 1 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))))) (by decide +kernel)

private theorem node0000111 : Safe small (child small 2 1 (child small 1 1 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))))) (child small 2 1 (child small 1 1 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))))) :=
  valid_safe small cap.pre (.split 0 (.split 1 (.split 2 (.split 0 (.leaf 1 0) (.split 1 (.split 2 (.leaf 1 0) (.split 0 (.leaf 579885953 34159083485) (.leaf 1 0))) (.leaf 1 0))) (.split 0 (.split 1 (.split 2 (.split 0 (.leaf 1 0) (.leaf 1054893261 62313547738)) (.leaf 1 0)) (.leaf 1 0)) (.split 1 (.split 2 (.split 0 (.leaf 1034268388 263231687305) (.leaf 1063038559 123606038401)) (.split 0 (.leaf 875830210 103248152579) (.leaf 1031539787 60890097676))) (.split 2 (.split 0 (.leaf 896245857 81097197460) (.leaf 1 0)) (.leaf 1 0))))) (.leaf 1 0)) (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 267709328 126118203419) (.split 2 (.leaf 972038887 120402851412) (.leaf 1012205325 293921214733))) (.split 1 (.split 2 (.split 0 (.leaf 92976364 5451468337) (.leaf 858433245 105131922658)) (.split 0 (.leaf 319000428 38213840755) (.leaf 932011942 225208779711))) (.split 2 (.leaf 1 0) (.split 0 (.leaf 1 0) (.leaf 905365400 84688320613))))) (.split 0 (.leaf 539271451 476660264940) (.split 1 (.leaf 821252837 411043011894) (.split 2 (.leaf 428126267 130832388589) (.split 0 (.leaf 844400767 77577500256) (.leaf 758770605 148838923348)))))) (.split 2 (.split 0 (.split 1 (.leaf 1 0) (.split 2 (.leaf 814946503 32835206049) (.leaf 1007428463 98362317009))) (.leaf 1 0)) (.split 0 (.split 1 (.split 2 (.leaf 1053377267 170183098580) (.leaf 921808127 64958878784)) (.leaf 224410661 61310487600)) (.split 1 (.leaf 1 0) (.split 2 (.leaf 810102849 77347754990) (.leaf 814294078 33571317641)))))))
      (child small 2 1 (child small 1 1 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))))) (child small 2 1 (child small 1 1 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))))) (by decide +kernel)

private theorem node000011 : Safe small (child small 1 1 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo)))))) (child small 1 1 (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux)))))) :=
  split_safe small cap.pre 2 _ _ node0000110 node0000111

private theorem node00001 : Safe small (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo))))) (child small 1 1 (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux))))) :=
  split_safe small cap.pre 1 _ _ node000010 node000011

private theorem node0000 : Safe small (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 lo)))) (child small 0 0 (child small 1 0 (child small 0 0 (child small 0 0 aux)))) :=
  split_safe small cap.pre 1 _ _ node00000 node00001

private theorem node0001 : Safe small (child small 0 1 (child small 1 0 (child small 0 0 (child small 0 0 lo)))) (child small 0 1 (child small 1 0 (child small 0 0 (child small 0 0 aux)))) :=
  valid_safe small cap.pre (.split 1 (.leaf 978303581 43676666511957) (.split 1 (.split 2 (.split 0 (.leaf 747316525 3170172102613) (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 942352259 117647308272) (.leaf 456717698 158710620709)) (.leaf 802467052 598375775547)) (.split 0 (.split 1 (.leaf 1 0) (.leaf 968070515 81644203061)) (.leaf 1042523886 267913976885))) (.split 2 (.leaf 65674637 115832306145) (.split 0 (.leaf 813847198 393978891599) (.leaf 799343801 795620162007))))) (.split 0 (.split 1 (.split 2 (.split 0 (.leaf 181685261 54622078189) (.leaf 796707777 49431686272)) (.split 0 (.leaf 816167403 547237697959) (.leaf 58576901 18410734695))) (.leaf 1051264247 1647267016636)) (.split 1 (.split 2 (.leaf 1 0) (.split 0 (.leaf 1 0) (.split 1 (.leaf 1 0) (.leaf 1058009869 92212589653)))) (.split 2 (.split 0 (.leaf 1033802533 13900964102) (.split 1 (.leaf 894138223 166556082369) (.leaf 1060337759 51897295816))) (.split 0 (.split 1 (.leaf 313581129 51678815558) (.leaf 11067860 566917911)) (.leaf 946227545 484169515339)))))) (.split 2 (.leaf 499494432 5869389341081) (.split 0 (.leaf 984999133 4998829749433) (.split 1 (.leaf 839035801 1933460003268) (.split 2 (.split 0 (.split 1 (.split 2 (.leaf 276658651 20177048500) (.leaf 969003473 166372808705)) (.leaf 1065232783 355990865250)) (.leaf 1014424622 668449011033)) (.leaf 806837095 978408247131)))))))
      (child small 0 1 (child small 1 0 (child small 0 0 (child small 0 0 lo)))) (child small 0 1 (child small 1 0 (child small 0 0 (child small 0 0 aux)))) (by decide +kernel)

private theorem node000 : Safe small (child small 1 0 (child small 0 0 (child small 0 0 lo))) (child small 1 0 (child small 0 0 (child small 0 0 aux))) :=
  split_safe small cap.pre 0 _ _ node0000 node0001

private theorem node001 : Safe small (child small 1 1 (child small 0 0 (child small 0 0 lo))) (child small 1 1 (child small 0 0 (child small 0 0 aux))) :=
  valid_safe small cap.pre (.split 1 (.leaf 1 0) (.split 0 (.leaf 1 0) (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 (.leaf 540345988 507020135065) (.split 0 (.leaf 759149861 339470249995) (.leaf 659566235 100197903863))) (.split 2 (.split 0 (.leaf 354789601 80683663943) (.leaf 18596659 54062875)) (.leaf 689903138 2592438085))) (.split 1 (.split 2 (.split 0 (.leaf 1 0) (.leaf 782572698 103011491147)) (.leaf 1 0)) (.leaf 1 0))) (.split 0 (.split 1 (.split 2 (.leaf 1 0) (.split 0 (.leaf 548764625 82473017677) (.leaf 1 0))) (.leaf 1 0)) (.leaf 1 0))) (.leaf 1 0))))
      (child small 1 1 (child small 0 0 (child small 0 0 lo))) (child small 1 1 (child small 0 0 (child small 0 0 aux))) (by decide +kernel)

private theorem node00 : Safe small (child small 0 0 (child small 0 0 lo)) (child small 0 0 (child small 0 0 aux)) :=
  split_safe small cap.pre 1 _ _ node000 node001

private theorem node01 : Safe small (child small 0 1 (child small 0 0 lo)) (child small 0 1 (child small 0 0 aux)) :=
  valid_safe small cap.pre (.split 1 (.leaf 363513720 49036882148609) (.split 1 (.leaf 1 0) (.split 0 (.leaf 538437803 4893117477078) (.split 1 (.split 2 (.leaf 931633933 4659167908492) (.split 0 (.split 1 (.split 2 (.leaf 723931151 248560183496) (.leaf 167138868 130060064431)) (.split 2 (.leaf 1 0) (.leaf 710724108 114984190877))) (.leaf 795198543 1513488331522))) (.split 2 (.split 1 (.leaf 1 0) (.split 0 (.split 2 (.leaf 409780895 88922940568) (.leaf 1 0)) (.leaf 75473348 63014624275))) (.leaf 792936960 24768676247))))))
      (child small 0 1 (child small 0 0 lo)) (child small 0 1 (child small 0 0 aux)) (by decide +kernel)

private theorem node0 : Safe small (child small 0 0 lo) (child small 0 0 aux) :=
  split_safe small cap.pre 0 _ _ node00 node01

private theorem node1 : Safe small (child small 0 1 lo) (child small 0 1 aux) :=
  valid_safe small cap.pre (.leaf 4879420 622345016491)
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

end T22.ForceBern.Marked02U
