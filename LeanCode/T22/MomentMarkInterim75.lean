import T22.MomentMarkAccounting
import T22.MomentMarkInterim50
import T22.FaceMarkedClose8
import T22.FaceMarkedClose9
import T22.FaceMarkedClose10
import T22.FaceMarkedClose29
import T22.FaceMarkedClose30
import T22.FaceMarkedClose43
import T22.FaceMarkedClose56
import T22.FaceMarkedClose59
import T22.FaceMarkedClose61
import T22.FaceMarkedClose62
import T22.FaceMarkedClose63
import T22.FaceMarkedClose66
import T22.FaceMarkedClose81
import T22.FaceMarkedClose82
import T22.FaceMarkedClose86
import T22.FaceMarkedClose87
import T22.FaceMarkedClose88
import T22.FaceMarkedClose89
import T22.FaceMarkedClose90
import T22.FaceMarkedClose92
import T22.FaceMarkedClose93
import T22.FaceMarkedClose94
import T22.FaceMarkedClose95
import T22.FaceMarkedClose96
import T22.FaceMarkedClose109

namespace T22.Moment.Marked

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

-- covered [0, 1, 3, 4, 5, 6, 7, 11, 12, 13, 25, 26, 27, 28, 31, 33, 34, 41, 44, 49, 72, 78, 79, 91, 98, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 36, 37, 39, 40, 42, 45, 46, 47, 48, 54, 55, 58, 80, 8, 9, 10, 29, 30, 43, 56, 59, 61, 62, 63, 66, 81, 82, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 109]
def checked75 : List ℕ := [8, 9, 10, 29, 30, 43, 56, 59, 61, 62, 63, 66, 81, 82, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 109] ++ checked50

theorem paid75 : Paid checked75 :=
  Paid.step (i:=8) closed8 <|
  Paid.step (i:=9) closed9 <|
  Paid.step (i:=10) closed10 <|
  Paid.step (i:=29) closed29 <|
  Paid.step (i:=30) closed30 <|
  Paid.step (i:=43) closed43 <|
  Paid.step (i:=56) closed56 <|
  Paid.step (i:=59) closed59 <|
  Paid.step (i:=61) closed61 <|
  Paid.step (i:=62) closed62 <|
  Paid.step (i:=63) closed63 <|
  Paid.step (i:=66) closed66 <|
  Paid.step (i:=81) closed81 <|
  Paid.step (i:=82) closed82 <|
  Paid.step (i:=86) closed86 <|
  Paid.step (i:=87) closed87 <|
  Paid.step (i:=88) closed88 <|
  Paid.step (i:=89) closed89 <|
  Paid.step (i:=90) closed90 <|
  Paid.step (i:=92) closed92 <|
  Paid.step (i:=93) closed93 <|
  Paid.step (i:=94) closed94 <|
  Paid.step (i:=95) closed95 <|
  Paid.step (i:=96) closed96 <|
  Paid.step (i:=109) closed109 <|
  paid50

theorem part75 : Remaining checked75 → AllSolved := paid75.complete

end T22.Moment.Marked
