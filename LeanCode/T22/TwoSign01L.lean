import T22.TwoBern01L
namespace T22.ForceBern.Marked01L
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private theorem node0 : Safe small (child small 0 0 lo) (child small 0 0 aux) :=
  valid_safe small cap.pre (.split 1 (.split 0 (.leaf 1 0) (.split 1 (.split 0 (.split 1 (.split 0 (.split 2 (.split 1 (.split 0 (.leaf 938114309 666641236568) (.split 2 (.leaf 955654515 644003340064) (.leaf 390984243 159345738494))) (.split 0 (.split 2 (.leaf 994750512 445830614945) (.leaf 1071097069 335924314570)) (.split 2 (.leaf 1073094273 305599631894) (.leaf 1 0)))) (.split 1 (.split 0 (.split 1 (.leaf 993128165 437221872604) (.leaf 687253087 217343741914)) (.split 2 (.leaf 875005064 28673882955) (.leaf 1014775459 284118451388))) (.leaf 47126359 5174465817))) (.split 2 (.split 1 (.split 0 (.leaf 847889060 145582486227) (.split 2 (.leaf 706840805 277874752731) (.leaf 461587963 113541607604))) (.leaf 1 0)) (.leaf 1 0))) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0))) (.leaf 1 0))
      (child small 0 0 lo) (child small 0 0 aux) (by decide +kernel)

private theorem node100 : Safe small (child small 0 0 (child small 1 0 (child small 0 1 lo))) (child small 0 0 (child small 1 0 (child small 0 1 aux))) :=
  valid_safe small cap.pre (.split 1 (.leaf 848513717 183485663257) (.split 0 (.leaf 415954819 182289153791) (.split 1 (.split 0 (.split 1 (.split 2 (.leaf 655722847 59442021697) (.split 0 (.split 1 (.leaf 351081853 10754664597) (.leaf 741970620 52137721007)) (.leaf 591083010 39974114029))) (.split 2 (.leaf 859599740 164859908537) (.split 0 (.split 2 (.leaf 27219373 3053724009) (.leaf 739136479 124458630765)) (.leaf 378290439 56134398868)))) (.leaf 67479938 5781144911)) (.leaf 831837847 206982723715))))
      (child small 0 0 (child small 1 0 (child small 0 1 lo))) (child small 0 0 (child small 1 0 (child small 0 1 aux))) (by decide +kernel)

private theorem node1010 : Safe small (child small 1 0 (child small 0 1 (child small 1 0 (child small 0 1 lo)))) (child small 1 0 (child small 0 1 (child small 1 0 (child small 0 1 aux)))) :=
  valid_safe small cap.pre (.split 0 (.split 1 (.split 0 (.split 2 (.leaf 215810473 105945188721) (.split 1 (.leaf 983355121 497864391054) (.split 0 (.split 1 (.leaf 994710959 216419200231) (.split 2 (.leaf 386568637 106582752547) (.leaf 1073465749 459729543986))) (.split 2 (.split 1 (.leaf 397794691 127013666517) (.leaf 411346280 204109822767)) (.leaf 963454689 479889813520))))) (.leaf 1053370157 663476995429)) (.split 0 (.split 2 (.split 1 (.split 0 (.leaf 1 0) (.split 1 (.leaf 1 0) (.leaf 964158242 210393873163))) (.split 0 (.split 1 (.leaf 305074268 100304818759) (.leaf 189269965 29491409774)) (.split 2 (.leaf 558889499 270276527483) (.leaf 1062127082 374603564193)))) (.split 1 (.leaf 1 0) (.split 0 (.leaf 1 0) (.split 1 (.leaf 573523828 147222020849) (.leaf 1 0))))) (.split 2 (.split 1 (.split 0 (.leaf 993728747 359620856942) (.split 1 (.leaf 1073637410 260002376137) (.leaf 1062983444 370316696961))) (.leaf 211195327 112377213637)) (.split 1 (.split 0 (.split 1 (.leaf 521434609 95226875986) (.split 2 (.leaf 223816237 53275738850) (.leaf 748816157 261792415143))) (.leaf 722400449 39253846210)) (.split 0 (.leaf 1069890657 430212072298) (.split 1 (.leaf 55056598 21083189471) (.leaf 547403033 153872356190))))))) (.split 1 (.leaf 309229556 192171771603) (.split 0 (.leaf 487687443 214276715786) (.split 2 (.leaf 601381301 317205950141) (.split 1 (.split 0 (.split 2 (.split 1 (.leaf 923715809 241434602444) (.leaf 599274078 235770625277)) (.leaf 676459300 259696741787)) (.leaf 2361367 1096591965)) (.leaf 800548328 441345714563))))))
      (child small 1 0 (child small 0 1 (child small 1 0 (child small 0 1 lo)))) (child small 1 0 (child small 0 1 (child small 1 0 (child small 0 1 aux)))) (by decide +kernel)

private theorem node1011 : Safe small (child small 1 1 (child small 0 1 (child small 1 0 (child small 0 1 lo)))) (child small 1 1 (child small 0 1 (child small 1 0 (child small 0 1 aux)))) :=
  valid_safe small cap.pre (.split 0 (.split 1 (.leaf 1 0) (.split 0 (.leaf 1 0) (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 770942537 193362787157) (.leaf 343288851 47906681339)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)))) (.split 1 (.split 0 (.split 2 (.split 1 (.split 0 (.split 1 (.leaf 571719243 31824675856) (.leaf 917955572 85970386723)) (.leaf 1 0)) (.split 0 (.leaf 102666767 15845628450) (.split 1 (.leaf 937551514 145006578265) (.leaf 736698006 75484075915)))) (.split 1 (.leaf 1 0) (.split 0 (.split 1 (.leaf 552775717 68301496466) (.leaf 800928084 60233519701)) (.leaf 1 0)))) (.split 1 (.leaf 1 0) (.split 2 (.split 0 (.leaf 1 0) (.leaf 474665103 33621228557)) (.leaf 1 0)))) (.split 0 (.split 1 (.leaf 894026369 263127477325) (.split 2 (.leaf 1046660642 256879973955) (.split 0 (.leaf 788680556 152159115231) (.split 1 (.leaf 812605003 108281708488) (.leaf 432933917 83477460165))))) (.split 2 (.split 1 (.split 0 (.split 2 (.leaf 1003093189 344656728474) (.leaf 984980073 254960322410)) (.leaf 1027196418 408806381695)) (.split 0 (.split 1 (.leaf 1 0) (.leaf 989319404 162858830147)) (.split 2 (.leaf 1025219600 231448833437) (.split 1 (.leaf 1039580412 125264667685) (.leaf 1001252722 224886532019))))) (.split 1 (.split 0 (.split 1 (.leaf 818433893 167801087707) (.leaf 1 0)) (.split 2 (.split 1 (.leaf 1062302183 283350660413) (.leaf 519108669 84938777750)) (.leaf 407099573 108853955804))) (.split 0 (.leaf 1 0) (.split 1 (.leaf 1 0) (.leaf 665811599 80649580224))))))))
      (child small 1 1 (child small 0 1 (child small 1 0 (child small 0 1 lo)))) (child small 1 1 (child small 0 1 (child small 1 0 (child small 0 1 aux)))) (by decide +kernel)

private theorem node101 : Safe small (child small 0 1 (child small 1 0 (child small 0 1 lo))) (child small 0 1 (child small 1 0 (child small 0 1 aux))) :=
  split_safe small cap.pre 1 _ _ node1010 node1011

private theorem node10 : Safe small (child small 1 0 (child small 0 1 lo)) (child small 1 0 (child small 0 1 aux)) :=
  split_safe small cap.pre 0 _ _ node100 node101

private theorem node11 : Safe small (child small 1 1 (child small 0 1 lo)) (child small 1 1 (child small 0 1 aux)) :=
  valid_safe small cap.pre (.split 1 (.split 0 (.split 0 (.split 0 (.leaf 62372667 6626772970) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.split 0 (.split 1 (.split 0 (.leaf 1003141613 517689287822) (.split 0 (.split 2 (.split 1 (.split 0 (.split 1 (.leaf 1110953 54724334) (.leaf 955570522 17350943899)) (.leaf 459946452 21154753973)) (.leaf 843703040 7424029947)) (.split 1 (.leaf 512810482 12619996803) (.leaf 1 0))) (.split 2 (.leaf 1002497152 30506950077) (.split 1 (.leaf 161778601 5310322156) (.leaf 1 0))))) (.split 0 (.split 0 (.leaf 950691275 437891994594) (.leaf 225238431 803198524)) (.leaf 1 0))) (.leaf 1 0)))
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

end T22.ForceBern.Marked01L
