import T22.MomentMarkAccounting
import T22.MomentMarkInterim25
import T22.FaceMarkedClose14
import T22.FaceMarkedClose15
import T22.FaceMarkedClose16
import T22.FaceMarkedClose17
import T22.FaceMarkedClose18
import T22.FaceMarkedClose19
import T22.FaceMarkedClose20
import T22.FaceMarkedClose21
import T22.FaceMarkedClose22
import T22.FaceMarkedClose23
import T22.FaceMarkedClose24
import T22.FaceMarkedClose32
import T22.FaceMarkedClose36
import T22.FaceMarkedClose37
import T22.FaceMarkedClose39
import T22.FaceMarkedClose40
import T22.FaceMarkedClose42
import T22.FaceMarkedClose45
import T22.FaceMarkedClose46
import T22.FaceMarkedClose47
import T22.FaceMarkedClose48
import T22.FaceMarkedClose54
import T22.FaceMarkedClose55
import T22.FaceMarkedClose58
import T22.FaceMarkedClose80

namespace T22.Moment.Marked

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

-- covered [0, 1, 3, 4, 5, 6, 7, 11, 12, 13, 25, 26, 27, 28, 31, 33, 34, 41, 44, 49, 72, 78, 79, 91, 98, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 36, 37, 39, 40, 42, 45, 46, 47, 48, 54, 55, 58, 80]
def checked50 : List ℕ := [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 36, 37, 39, 40, 42, 45, 46, 47, 48, 54, 55, 58, 80] ++ checked25

theorem paid50 : Paid checked50 :=
  Paid.step (i:=14) closed14 <|
  Paid.step (i:=15) closed15 <|
  Paid.step (i:=16) closed16 <|
  Paid.step (i:=17) closed17 <|
  Paid.step (i:=18) closed18 <|
  Paid.step (i:=19) closed19 <|
  Paid.step (i:=20) closed20 <|
  Paid.step (i:=21) closed21 <|
  Paid.step (i:=22) closed22 <|
  Paid.step (i:=23) closed23 <|
  Paid.step (i:=24) closed24 <|
  Paid.step (i:=32) closed32 <|
  Paid.step (i:=36) closed36 <|
  Paid.step (i:=37) closed37 <|
  Paid.step (i:=39) closed39 <|
  Paid.step (i:=40) closed40 <|
  Paid.step (i:=42) closed42 <|
  Paid.step (i:=45) closed45 <|
  Paid.step (i:=46) closed46 <|
  Paid.step (i:=47) closed47 <|
  Paid.step (i:=48) closed48 <|
  Paid.step (i:=54) closed54 <|
  Paid.step (i:=55) closed55 <|
  Paid.step (i:=58) closed58 <|
  Paid.step (i:=80) closed80 <|
  paid25

theorem part50 : Remaining checked50 → AllSolved := paid50.complete

end T22.Moment.Marked
