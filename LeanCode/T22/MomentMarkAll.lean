import T22.MomentMarkAccounting
import T22.MomentMarkInterim100
import T22.FaceMarkedClose2
import T22.FaceMarkedClose51
import T22.FaceMarkedClose52
import T22.FaceMarkedClose99
import T22.FaceMarkedClose100
import T22.FaceMarkedClose101
import T22.FaceMarkedClose103
import T22.FaceMarkedClose104
import T22.FaceMarkedClose105
import T22.FaceMarkedClose107

namespace T22.Moment.Marked

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

-- covered [0, 1, 3, 4, 5, 6, 7, 11, 12, 13, 25, 26, 27, 28, 31, 33, 34, 41, 44, 49, 72, 78, 79, 91, 98, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 36, 37, 39, 40, 42, 45, 46, 47, 48, 54, 55, 58, 80, 8, 9, 10, 29, 30, 43, 56, 59, 61, 62, 63, 66, 81, 82, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 109, 35, 38, 50, 53, 57, 60, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 83, 84, 85, 97, 102, 106, 108, 2, 51, 52, 99, 100, 101, 103, 104, 105, 107]
def checked110 : List ℕ := [2, 51, 52, 99, 100, 101, 103, 104, 105, 107] ++ checked100

theorem paid110 : Paid checked110 :=
  Paid.step (i:=2) closed2 <|
  Paid.step (i:=51) closed51 <|
  Paid.step (i:=52) closed52 <|
  Paid.step (i:=99) closed99 <|
  Paid.step (i:=100) closed100 <|
  Paid.step (i:=101) closed101 <|
  Paid.step (i:=103) closed103 <|
  Paid.step (i:=104) closed104 <|
  Paid.step (i:=105) closed105 <|
  Paid.step (i:=107) closed107 <|
  paid100

theorem all_solved : AllSolved := paid110.finished (by decide +kernel)

end T22.Moment.Marked
