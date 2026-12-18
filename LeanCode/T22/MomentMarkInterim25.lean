import T22.MomentMarkAccounting
import T22.FaceMarkedClose0
import T22.FaceMarkedClose1
import T22.FaceMarkedClose3
import T22.FaceMarkedClose4
import T22.FaceMarkedClose5
import T22.FaceMarkedClose6
import T22.FaceMarkedClose7
import T22.FaceMarkedClose11
import T22.FaceMarkedClose12
import T22.FaceMarkedClose13
import T22.FaceMarkedClose25
import T22.FaceMarkedClose26
import T22.FaceMarkedClose27
import T22.FaceMarkedClose28
import T22.FaceMarkedClose31
import T22.FaceMarkedClose33
import T22.FaceMarkedClose34
import T22.FaceMarkedClose41
import T22.FaceMarkedClose44
import T22.FaceMarkedClose49
import T22.FaceMarkedClose72
import T22.FaceMarkedClose78
import T22.FaceMarkedClose79
import T22.FaceMarkedClose91
import T22.FaceMarkedClose98

namespace T22.Moment.Marked

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

-- covered [0, 1, 3, 4, 5, 6, 7, 11, 12, 13, 25, 26, 27, 28, 31, 33, 34, 41, 44, 49, 72, 78, 79, 91, 98]
def checked25 : List ℕ := [0, 1, 3, 4, 5, 6, 7, 11, 12, 13, 25, 26, 27, 28, 31, 33, 34, 41, 44, 49, 72, 78, 79, 91, 98]

theorem paid25 : Paid checked25 :=
  Paid.step (i:=0) closed0 <|
  Paid.step (i:=1) closed1 <|
  Paid.step (i:=3) closed3 <|
  Paid.step (i:=4) closed4 <|
  Paid.step (i:=5) closed5 <|
  Paid.step (i:=6) closed6 <|
  Paid.step (i:=7) closed7 <|
  Paid.step (i:=11) closed11 <|
  Paid.step (i:=12) closed12 <|
  Paid.step (i:=13) closed13 <|
  Paid.step (i:=25) closed25 <|
  Paid.step (i:=26) closed26 <|
  Paid.step (i:=27) closed27 <|
  Paid.step (i:=28) closed28 <|
  Paid.step (i:=31) closed31 <|
  Paid.step (i:=33) closed33 <|
  Paid.step (i:=34) closed34 <|
  Paid.step (i:=41) closed41 <|
  Paid.step (i:=44) closed44 <|
  Paid.step (i:=49) closed49 <|
  Paid.step (i:=72) closed72 <|
  Paid.step (i:=78) closed78 <|
  Paid.step (i:=79) closed79 <|
  Paid.step (i:=91) closed91 <|
  Paid.step (i:=98) closed98 <|
  Paid.nil

theorem part25 : Remaining checked25 → AllSolved := paid25.complete

end T22.Moment.Marked
