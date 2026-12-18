import T22.RankTiltBank00
import T22.RankTiltBank01
import T22.RankTiltBank02
import T22.RankTiltBank03
import T22.RankTiltBank04
import T22.RankTiltBank05
import T22.RankTiltBank06
import T22.RankTiltBank07
import T22.RankTiltBank08
import T22.RankTiltBank09
import T22.RankTiltBank10
import T22.RankTiltBank11
import T22.RankTiltBank12
import T22.RankTiltBank13
import T22.RankTiltBank14
import T22.RankTiltBank15
import T22.RankTiltBank16
import T22.RankTiltBank17
import T22.RankTiltBank18
import T22.RankTiltBank19
import T22.RankTiltBank20
import T22.RankTiltBank21
import T22.RankTiltBank22

noncomputable section
namespace T22.Rank.Direct.Tilted
open Scalar
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private theorem bank4 : rowValid ⟨0,0,0,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,0,4⟩) = true) h)
private theorem bank20 : rowValid ⟨0,0,1,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,1,4⟩) = true) h)
private theorem bank36 : rowValid ⟨0,0,2,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,2,4⟩) = true) h)
private theorem bank52 : rowValid ⟨0,0,3,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,3,4⟩) = true) h)
private theorem bank68 : rowValid ⟨0,0,4,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,4,4⟩) = true) h)
private theorem bank80 : rowValid ⟨0,0,5,0⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,5,0⟩) = true) h)
private theorem bank81 : rowValid ⟨0,0,5,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,5,1⟩) = true) h)
private theorem bank82 : rowValid ⟨0,0,5,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,5,2⟩) = true) h)
private theorem bank83 : rowValid ⟨0,0,5,3⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,5,3⟩) = true) h)
private theorem bank84 : rowValid ⟨0,0,5,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,5,4⟩) = true) h)
private theorem bank96 : rowValid ⟨0,0,6,0⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,6,0⟩) = true) h)
private theorem bank97 : rowValid ⟨0,0,6,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,6,1⟩) = true) h)
private theorem bank98 : rowValid ⟨0,0,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,6,2⟩) = true) h)
private theorem bank99 : rowValid ⟨0,0,6,3⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,6,3⟩) = true) h)
private theorem bank100 : rowValid ⟨0,0,6,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,0,6,4⟩) = true) h)
private theorem bank1122 : rowValid ⟨1,0,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨1,0,6,2⟩) = true) h)
private theorem bank149 : rowValid ⟨0,1,1,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,1,5⟩) = true) h)
private theorem bank165 : rowValid ⟨0,1,2,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,2,5⟩) = true) h)
private theorem bank181 : rowValid ⟨0,1,3,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,3,5⟩) = true) h)
private theorem bank197 : rowValid ⟨0,1,4,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,4,5⟩) = true) h)
private theorem bank209 : rowValid ⟨0,1,5,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,5,1⟩) = true) h)
private theorem bank210 : rowValid ⟨0,1,5,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,5,2⟩) = true) h)
private theorem bank211 : rowValid ⟨0,1,5,3⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,5,3⟩) = true) h)
private theorem bank212 : rowValid ⟨0,1,5,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,5,4⟩) = true) h)
private theorem bank213 : rowValid ⟨0,1,5,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,5,5⟩) = true) h)
private theorem bank224 : rowValid ⟨0,1,6,0⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,6,0⟩) = true) h)
private theorem bank225 : rowValid ⟨0,1,6,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,6,1⟩) = true) h)
private theorem bank226 : rowValid ⟨0,1,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,6,2⟩) = true) h)
private theorem bank227 : rowValid ⟨0,1,6,3⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,6,3⟩) = true) h)
private theorem bank228 : rowValid ⟨0,1,6,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,6,4⟩) = true) h)
private theorem bank229 : rowValid ⟨0,1,6,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,1,6,5⟩) = true) h)
private theorem bank1250 : rowValid ⟨1,1,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨1,1,6,2⟩) = true) h)
private theorem bank294 : rowValid ⟨0,2,2,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,2,6⟩) = true) h)
private theorem bank310 : rowValid ⟨0,2,3,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,3,6⟩) = true) h)
private theorem bank326 : rowValid ⟨0,2,4,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,4,6⟩) = true) h)
private theorem bank337 : rowValid ⟨0,2,5,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,5,1⟩) = true) h)
private theorem bank340 : rowValid ⟨0,2,5,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,5,4⟩) = true) h)
private theorem bank341 : rowValid ⟨0,2,5,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,5,5⟩) = true) h)
private theorem bank342 : rowValid ⟨0,2,5,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,5,6⟩) = true) h)
private theorem bank1362 : rowValid ⟨1,2,5,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨1,2,5,2⟩) = true) h)
private theorem bank352 : rowValid ⟨0,2,6,0⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,6,0⟩) = true) h)
private theorem bank353 : rowValid ⟨0,2,6,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,6,1⟩) = true) h)
private theorem bank354 : rowValid ⟨0,2,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,6,2⟩) = true) h)
private theorem bank355 : rowValid ⟨0,2,6,3⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,6,3⟩) = true) h)
private theorem bank356 : rowValid ⟨0,2,6,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,6,4⟩) = true) h)
private theorem bank357 : rowValid ⟨0,2,6,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,6,5⟩) = true) h)
private theorem bank358 : rowValid ⟨0,2,6,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,2,6,6⟩) = true) h)
private theorem bank1378 : rowValid ⟨1,2,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨1,2,6,2⟩) = true) h)
private theorem bank439 : rowValid ⟨0,3,3,7⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,3,7⟩) = true) h)
private theorem bank454 : rowValid ⟨0,3,4,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,4,6⟩) = true) h)
private theorem bank455 : rowValid ⟨0,3,4,7⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,4,7⟩) = true) h)
private theorem bank464 : rowValid ⟨0,3,5,0⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,5,0⟩) = true) h)
private theorem bank465 : rowValid ⟨0,3,5,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,5,1⟩) = true) h)
private theorem bank466 : rowValid ⟨0,3,5,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,5,2⟩) = true) h)
private theorem bank467 : rowValid ⟨0,3,5,3⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,5,3⟩) = true) h)
private theorem bank468 : rowValid ⟨0,3,5,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,5,4⟩) = true) h)
private theorem bank469 : rowValid ⟨0,3,5,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,5,5⟩) = true) h)
private theorem bank470 : rowValid ⟨0,3,5,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,5,6⟩) = true) h)
private theorem bank471 : rowValid ⟨0,3,5,7⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,5,7⟩) = true) h)
private theorem bank1490 : rowValid ⟨1,3,5,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨1,3,5,2⟩) = true) h)
private theorem bank480 : rowValid ⟨0,3,6,0⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,6,0⟩) = true) h)
private theorem bank481 : rowValid ⟨0,3,6,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,6,1⟩) = true) h)
private theorem bank482 : rowValid ⟨0,3,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,6,2⟩) = true) h)
private theorem bank483 : rowValid ⟨0,3,6,3⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,6,3⟩) = true) h)
private theorem bank484 : rowValid ⟨0,3,6,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,6,4⟩) = true) h)
private theorem bank485 : rowValid ⟨0,3,6,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,6,5⟩) = true) h)
private theorem bank486 : rowValid ⟨0,3,6,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,6,6⟩) = true) h)
private theorem bank487 : rowValid ⟨0,3,6,7⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,3,6,7⟩) = true) h)
private theorem bank1506 : rowValid ⟨1,3,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨1,3,6,2⟩) = true) h)
private theorem bank576 : rowValid ⟨0,4,4,0⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,4,0⟩) = true) h)
private theorem bank577 : rowValid ⟨0,4,4,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,4,1⟩) = true) h)
private theorem bank578 : rowValid ⟨0,4,4,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,4,2⟩) = true) h)
private theorem bank581 : rowValid ⟨0,4,4,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,4,5⟩) = true) h)
private theorem bank582 : rowValid ⟨0,4,4,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,4,6⟩) = true) h)
private theorem bank583 : rowValid ⟨0,4,4,7⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,4,7⟩) = true) h)
private theorem bank584 : rowValid ⟨0,4,4,8⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,4,8⟩) = true) h)
private theorem bank1602 : rowValid ⟨1,4,4,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨1,4,4,2⟩) = true) h)
private theorem bank592 : rowValid ⟨0,4,5,0⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,5,0⟩) = true) h)
private theorem bank593 : rowValid ⟨0,4,5,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,5,1⟩) = true) h)
private theorem bank594 : rowValid ⟨0,4,5,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,5,2⟩) = true) h)
private theorem bank595 : rowValid ⟨0,4,5,3⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,5,3⟩) = true) h)
private theorem bank596 : rowValid ⟨0,4,5,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,5,4⟩) = true) h)
private theorem bank597 : rowValid ⟨0,4,5,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,5,5⟩) = true) h)
private theorem bank598 : rowValid ⟨0,4,5,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,5,6⟩) = true) h)
private theorem bank599 : rowValid ⟨0,4,5,7⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,5,7⟩) = true) h)
private theorem bank600 : rowValid ⟨0,4,5,8⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,5,8⟩) = true) h)
private theorem bank1618 : rowValid ⟨1,4,5,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨1,4,5,2⟩) = true) h)
private theorem bank608 : rowValid ⟨0,4,6,0⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,6,0⟩) = true) h)
private theorem bank609 : rowValid ⟨0,4,6,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,6,1⟩) = true) h)
private theorem bank610 : rowValid ⟨0,4,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,6,2⟩) = true) h)
private theorem bank611 : rowValid ⟨0,4,6,3⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,6,3⟩) = true) h)
private theorem bank612 : rowValid ⟨0,4,6,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,6,4⟩) = true) h)
private theorem bank613 : rowValid ⟨0,4,6,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,6,5⟩) = true) h)
private theorem bank614 : rowValid ⟨0,4,6,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,6,6⟩) = true) h)
private theorem bank615 : rowValid ⟨0,4,6,7⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,6,7⟩) = true) h)
private theorem bank616 : rowValid ⟨0,4,6,8⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,4,6,8⟩) = true) h)
private theorem bank1634 : rowValid ⟨1,4,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨1,4,6,2⟩) = true) h)
private theorem bank720 : rowValid ⟨0,5,5,0⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,5,0⟩) = true) h)
private theorem bank721 : rowValid ⟨0,5,5,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,5,1⟩) = true) h)
private theorem bank722 : rowValid ⟨0,5,5,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,5,2⟩) = true) h)
private theorem bank723 : rowValid ⟨0,5,5,3⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,5,3⟩) = true) h)
private theorem bank724 : rowValid ⟨0,5,5,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,5,4⟩) = true) h)
private theorem bank725 : rowValid ⟨0,5,5,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,5,5⟩) = true) h)
private theorem bank726 : rowValid ⟨0,5,5,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,5,6⟩) = true) h)
private theorem bank727 : rowValid ⟨0,5,5,7⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,5,7⟩) = true) h)
private theorem bank728 : rowValid ⟨0,5,5,8⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,5,8⟩) = true) h)
private theorem bank729 : rowValid ⟨0,5,5,9⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,5,9⟩) = true) h)
private theorem bank1746 : rowValid ⟨1,5,5,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨1,5,5,2⟩) = true) h)
private theorem bank736 : rowValid ⟨0,5,6,0⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,6,0⟩) = true) h)
private theorem bank737 : rowValid ⟨0,5,6,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,6,1⟩) = true) h)
private theorem bank738 : rowValid ⟨0,5,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,6,2⟩) = true) h)
private theorem bank739 : rowValid ⟨0,5,6,3⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,6,3⟩) = true) h)
private theorem bank740 : rowValid ⟨0,5,6,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,6,4⟩) = true) h)
private theorem bank741 : rowValid ⟨0,5,6,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,6,5⟩) = true) h)
private theorem bank742 : rowValid ⟨0,5,6,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,6,6⟩) = true) h)
private theorem bank743 : rowValid ⟨0,5,6,7⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,6,7⟩) = true) h)
private theorem bank744 : rowValid ⟨0,5,6,8⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,6,8⟩) = true) h)
private theorem bank745 : rowValid ⟨0,5,6,9⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,5,6,9⟩) = true) h)
private theorem bank1762 : rowValid ⟨1,5,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨1,5,6,2⟩) = true) h)
private theorem bank864 : rowValid ⟨0,6,6,0⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,6,6,0⟩) = true) h)
private theorem bank865 : rowValid ⟨0,6,6,1⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,6,6,1⟩) = true) h)
private theorem bank866 : rowValid ⟨0,6,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,6,6,2⟩) = true) h)
private theorem bank867 : rowValid ⟨0,6,6,3⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,6,6,3⟩) = true) h)
private theorem bank868 : rowValid ⟨0,6,6,4⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,6,6,4⟩) = true) h)
private theorem bank869 : rowValid ⟨0,6,6,5⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,6,6,5⟩) = true) h)
private theorem bank870 : rowValid ⟨0,6,6,6⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,6,6,6⟩) = true) h)
private theorem bank871 : rowValid ⟨0,6,6,7⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,6,6,7⟩) = true) h)
private theorem bank872 : rowValid ⟨0,6,6,8⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,6,6,8⟩) = true) h)
private theorem bank873 : rowValid ⟨0,6,6,9⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,6,6,9⟩) = true) h)
private theorem bank874 : rowValid ⟨0,6,6,10⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨0,6,6,10⟩) = true) h)
private theorem bank1890 : rowValid ⟨1,6,6,2⟩ := fun h => False.elim ((by decide +kernel : ¬ present (Scalar.Kind.key ⟨1,6,6,2⟩) = true) h)
theorem rows760 :
    span (fun i => span (fun j =>
      span (fun c => rowValid ⟨0,i,j,c⟩) 0 (i+5) ∧ rowValid ⟨1,i,j,2⟩)
      i (7-i)) 0 7 :=
  ⟨⟨⟨⟨bank0,bank1,bank2,bank3,bank4,trivial⟩,bank1026⟩,
     ⟨⟨bank16,bank17,bank18,bank19,bank20,trivial⟩,bank1042⟩,
     ⟨⟨bank32,bank33,bank34,bank35,bank36,trivial⟩,bank1058⟩,
     ⟨⟨bank48,bank49,bank50,bank51,bank52,trivial⟩,bank1074⟩,
     ⟨⟨bank64,bank65,bank66,bank67,bank68,trivial⟩,bank1090⟩,
     ⟨⟨bank80,bank81,bank82,bank83,bank84,trivial⟩,bank1106⟩,
     ⟨⟨bank96,bank97,bank98,bank99,bank100,trivial⟩,bank1122⟩,trivial⟩,
   ⟨⟨⟨bank144,bank145,bank146,bank147,bank148,bank149,trivial⟩,bank1170⟩,
     ⟨⟨bank160,bank161,bank162,bank163,bank164,bank165,trivial⟩,bank1186⟩,
     ⟨⟨bank176,bank177,bank178,bank179,bank180,bank181,trivial⟩,bank1202⟩,
     ⟨⟨bank192,bank193,bank194,bank195,bank196,bank197,trivial⟩,bank1218⟩,
     ⟨⟨bank208,bank209,bank210,bank211,bank212,bank213,trivial⟩,bank1234⟩,
     ⟨⟨bank224,bank225,bank226,bank227,bank228,bank229,trivial⟩,bank1250⟩,trivial⟩,
   ⟨⟨⟨bank288,bank289,bank290,bank291,bank292,bank293,bank294,trivial⟩,bank1314⟩,
     ⟨⟨bank304,bank305,bank306,bank307,bank308,bank309,bank310,trivial⟩,bank1330⟩,
     ⟨⟨bank320,bank321,bank322,bank323,bank324,bank325,bank326,trivial⟩,bank1346⟩,
     ⟨⟨bank336,bank337,bank338,bank339,bank340,bank341,bank342,trivial⟩,bank1362⟩,
     ⟨⟨bank352,bank353,bank354,bank355,bank356,bank357,bank358,trivial⟩,bank1378⟩,trivial⟩,
   ⟨⟨⟨bank432,bank433,bank434,bank435,bank436,bank437,bank438,bank439,trivial⟩,bank1458⟩,
     ⟨⟨bank448,bank449,bank450,bank451,bank452,bank453,bank454,bank455,trivial⟩,bank1474⟩,
     ⟨⟨bank464,bank465,bank466,bank467,bank468,bank469,bank470,bank471,trivial⟩,bank1490⟩,
     ⟨⟨bank480,bank481,bank482,bank483,bank484,bank485,bank486,bank487,trivial⟩,bank1506⟩,trivial⟩,
   ⟨⟨⟨bank576,bank577,bank578,bank579,bank580,bank581,bank582,bank583,bank584,trivial⟩,bank1602⟩,
     ⟨⟨bank592,bank593,bank594,bank595,bank596,bank597,bank598,bank599,bank600,trivial⟩,bank1618⟩,
     ⟨⟨bank608,bank609,bank610,bank611,bank612,bank613,bank614,bank615,bank616,trivial⟩,bank1634⟩,trivial⟩,
   ⟨⟨⟨bank720,bank721,bank722,bank723,bank724,bank725,bank726,bank727,bank728,bank729,trivial⟩,bank1746⟩,
     ⟨⟨bank736,bank737,bank738,bank739,bank740,bank741,bank742,bank743,bank744,bank745,trivial⟩,bank1762⟩,trivial⟩,
   ⟨⟨⟨bank864,bank865,bank866,bank867,bank868,bank869,bank870,bank871,bank872,bank873,bank874,trivial⟩,bank1890⟩,trivial⟩,trivial⟩

theorem guaranteed {v : Scalar.Kind} (hv : v.valid) : rowValid v :=
  match v, hv with
  | ⟨e,i,j,c⟩, ⟨hij,hj,hcase⟩ =>
    have hj' : j ≤ 6 := hj
    have hi : i ≤ 6 := hij.trans hj
    have h := ((span.get (i := i) rows760 (by omega) (by omega)))
    have h' := span.get (i := j) h hij (by omega)
    hcase.elim
      (fun hh => by
        obtain ⟨rfl,hc⟩ := hh
        have hc' : c ≤ i+4 := hc
        exact span.get (i := c) h'.1 (by omega) (by omega))
      (fun hh => by
        obtain ⟨rfl,rfl⟩ := hh
        exact h'.2)


theorem envelope (k : Kind) (hv : k.v.valid) (hp : present k.v.key = true)
    (ha : k.u < 4) (hb : k.w < 4) :
    guarantee k 760 (select (loc k)) :=
  let r := guaranteed hv hp
  let a := span.get (i := k.u) r (Nat.zero_le _) ha
  span.get (i := k.w) a (Nat.zero_le _) hb

#print axioms envelope
end T22.Rank.Direct.Tilted
