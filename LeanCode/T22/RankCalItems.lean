import T22.RankCalSet00
import T22.RankCalSet01
import T22.RankCalSet02
import T22.RankCalSet03
import T22.RankCalSet04
import T22.RankCalSet05
import T22.RankCalSet06
import T22.RankCalSet07
import T22.RankCalSet08
import T22.RankCalSet09
import T22.RankCalSet10
import T22.RankCalSet11
import T22.RankCalSet12
import T22.RankCalSet13
import T22.RankCalSet14
import T22.RankCalSet15
import T22.RankCalSet16
import T22.RankCalSet17

namespace T22.Price.Cal
set_option maxRecDepth 12000
theorem approved (x : ℕ) : Approved (findItem x) :=
  (Approved.choose (Nat.blt x 20549) (Approved.choose (Nat.blt x 10244) (Approved.choose (Nat.blt x 3207) (Approved.choose (Nat.blt x 1229) (checkPage0 x) (checkPage1 x)) (Approved.choose (Nat.blt x 4368) (checkPage2 x) (checkPage3 x))) (Approved.choose (Nat.blt x 12490) (Approved.choose (Nat.blt x 11399) (checkPage4 x) (checkPage5 x)) (Approved.choose (Nat.blt x 18637) (checkPage6 x) (Approved.choose (Nat.blt x 19593) (checkPage7 x) (checkPage8 x))))) (Approved.choose (Nat.blt x 29157) (Approved.choose (Nat.blt x 28057) (Approved.choose (Nat.blt x 20893) (checkPage9 x) (checkPage10 x)) (Approved.choose (Nat.blt x 28877) (checkPage11 x) (checkPage12 x))) (Approved.choose (Nat.blt x 65664) (Approved.choose (Nat.blt x 37273) (checkPage13 x) (checkPage14 x)) (Approved.choose (Nat.blt x 75904) (checkPage15 x) (Approved.choose (Nat.blt x 93312) (checkPage16 x) (checkPage17 x))))))
#print axioms approved
end T22.Price.Cal
