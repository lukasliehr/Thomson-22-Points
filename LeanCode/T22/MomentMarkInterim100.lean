import T22.MomentMarkAccounting
import T22.MomentMarkInterim75
import T22.FaceMarkedClose35
import T22.FaceMarkedClose38
import T22.FaceMarkedClose50
import T22.FaceMarkedClose53
import T22.FaceMarkedClose57
import T22.FaceMarkedClose60
import T22.FaceMarkedClose64
import T22.FaceMarkedClose65
import T22.FaceMarkedClose67
import T22.FaceMarkedClose68
import T22.FaceMarkedClose69
import T22.FaceMarkedClose70
import T22.FaceMarkedClose71
import T22.FaceMarkedClose73
import T22.FaceMarkedClose74
import T22.FaceMarkedClose75
import T22.FaceMarkedClose76
import T22.FaceMarkedClose77
import T22.FaceMarkedClose83
import T22.FaceMarkedClose84
import T22.FaceMarkedClose85
import T22.FaceMarkedClose97
import T22.FaceMarkedClose102
import T22.FaceMarkedClose106
import T22.FaceMarkedClose108

namespace T22.Moment.Marked

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

-- covered [0, 1, 3, 4, 5, 6, 7, 11, 12, 13, 25, 26, 27, 28, 31, 33, 34, 41, 44, 49, 72, 78, 79, 91, 98, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 36, 37, 39, 40, 42, 45, 46, 47, 48, 54, 55, 58, 80, 8, 9, 10, 29, 30, 43, 56, 59, 61, 62, 63, 66, 81, 82, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 109, 35, 38, 50, 53, 57, 60, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 83, 84, 85, 97, 102, 106, 108]
def checked100 : List ℕ := [35, 38, 50, 53, 57, 60, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 83, 84, 85, 97, 102, 106, 108] ++ checked75

theorem paid100 : Paid checked100 :=
  Paid.step (i:=35) closed35 <|
  Paid.step (i:=38) closed38 <|
  Paid.step (i:=50) closed50 <|
  Paid.step (i:=53) closed53 <|
  Paid.step (i:=57) closed57 <|
  Paid.step (i:=60) closed60 <|
  Paid.step (i:=64) closed64 <|
  Paid.step (i:=65) closed65 <|
  Paid.step (i:=67) closed67 <|
  Paid.step (i:=68) closed68 <|
  Paid.step (i:=69) closed69 <|
  Paid.step (i:=70) closed70 <|
  Paid.step (i:=71) closed71 <|
  Paid.step (i:=73) closed73 <|
  Paid.step (i:=74) closed74 <|
  Paid.step (i:=75) closed75 <|
  Paid.step (i:=76) closed76 <|
  Paid.step (i:=77) closed77 <|
  Paid.step (i:=83) closed83 <|
  Paid.step (i:=84) closed84 <|
  Paid.step (i:=85) closed85 <|
  Paid.step (i:=97) closed97 <|
  Paid.step (i:=102) closed102 <|
  Paid.step (i:=106) closed106 <|
  Paid.step (i:=108) closed108 <|
  paid75

theorem part100 : Remaining checked100 → AllSolved := paid100.complete

end T22.Moment.Marked
