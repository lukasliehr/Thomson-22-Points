import T22.MomentRecipe
import T22.MomentCheck0
import T22.MomentCheck1
import T22.MomentCheck2
import T22.MomentCheck3
import T22.MomentCheck4
import T22.MomentCheck5
import T22.MomentCheck6
import T22.MomentCheck7
import T22.MomentCheck8
import T22.MomentCheck9
import T22.MomentCheck10

/-! Complete qx pricing plans before the residual expansion. Every
averaging map preserves graph labels and all its original conditions.
Each pair of every original rule uses its own checked interval. -/
noncomputable section
namespace T22.Moment.Interval
open Endgame Census
set_option maxRecDepth 12000
set_option maxHeartbeats 15000000

def perm455_1 : Equiv.Perm Vertex where
  toFun := ![1, 0, 2, 9, 8, 7, 6, 5, 4, 3, 10, 17, 16, 15, 14, 13, 12, 11, 18, 21, 20, 19]
  invFun := ![1, 0, 2, 9, 8, 7, 6, 5, 4, 3, 10, 17, 16, 15, 14, 13, 12, 11, 18, 21, 20, 19]
  left_inv := show ∀ i : Vertex, (![1, 0, 2, 9, 8, 7, 6, 5, 4, 3, 10, 17, 16, 15, 14, 13, 12, 11, 18, 21, 20, 19] : Vertex → Vertex) ((![1, 0, 2, 9, 8, 7, 6, 5, 4, 3, 10, 17, 16, 15, 14, 13, 12, 11, 18, 21, 20, 19] : Vertex → Vertex) i) = i from by decide +kernel
  right_inv := show ∀ i : Vertex, (![1, 0, 2, 9, 8, 7, 6, 5, 4, 3, 10, 17, 16, 15, 14, 13, 12, 11, 18, 21, 20, 19] : Vertex → Vertex) ((![1, 0, 2, 9, 8, 7, 6, 5, 4, 3, 10, 17, 16, 15, 14, 13, 12, 11, 18, 21, 20, 19] : Vertex → Vertex) i) = i from by decide +kernel

theorem perm455_1_ok : Iso (graph .r455) (graph .r455) perm455_1 := by unfold Iso; decide +kernel

def perm455_1_indices : List ℕ := [0, 6, 10, 9, 8, 7, 1, 5, 4, 3, 2, 12, 11, 30, 14, 33, 34, 26, 32, 31, 24, 29, 28, 27, 20, 25, 17, 23, 22, 21, 13, 19, 18, 15, 16, 36, 35, 37, 51, 53, 54, 48, 52, 47, 44, 50, 49, 43, 41, 46, 45, 38, 42, 39, 40, 57, 56, 55, 59, 58]
theorem perm455_1_stamps : relabelOK mesh455 perm455_1 perm455_1_indices := by unfold relabelOK; decide +kernel

/-- continuation/rules/262-four.qx -/
def task8 : Prescription .r262 :=
  ⟨seed262[0]' (by decide +kernel),word8,covered8,twice
    (show Stable .r262 (rules262[0]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,128739086179662436,28,19⟩

/-- continuation/rules/262-strong-degree-19.qx -/
def task9 : Prescription .r262 :=
  ⟨seed262[1]' (by decide +kernel),word9,covered9,twice
    (show Stable .r262 (rules262[1]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,1731683465477001,28,19⟩

/-- continuation/rules/262-strong-degree-4.qx -/
def task10 : Prescription .r262 :=
  ⟨seed262[2]' (by decide +kernel),word10,covered10,twice
    (show Stable .r262 (rules262[2]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,26728203855115876,30,19⟩

/-- continuation/rules/262-strong-plus-23.qx -/
def task11 : Prescription .r262 :=
  ⟨seed262[3]' (by decide +kernel),word11,covered11,twice
    (show Stable .r262 (rules262[3]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,63842784668224,25,19⟩

/-- continuation/rules/262-strong-plus-6.qx -/
def task12 : Prescription .r262 :=
  ⟨seed262[4]' (by decide +kernel),word12,covered12,twice
    (show Stable .r262 (rules262[4]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,40380204029764,25,19⟩

/-- continuation/rules/262-strong-plus-9.qx -/
def task13 : Prescription .r262 :=
  ⟨seed262[5]' (by decide +kernel),word13,covered13,twice
    (show Stable .r262 (rules262[5]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,45246353824681,25,19⟩

/-- continuation/rules/262-strong.qx -/
def task14 : Prescription .r262 :=
  ⟨seed262[6]' (by decide +kernel),word14,covered14,twice
    (show Stable .r262 (rules262[6]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,1448452695282849,28,19⟩

/-- equilibrium/proofs/262a.qx -/
def task32 : Prescription .r262 :=
  ⟨seed262[7]' (by decide +kernel),word32,covered32,twice
    (show Stable .r262 (rules262[7]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,2664031138596,23,19⟩

/-- equilibrium/proofs/262b.qx -/
def task33 : Prescription .r262 :=
  ⟨seed262[8]' (by decide +kernel),word33,covered33,twice
    (show Stable .r262 (rules262[8]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,2592228801600,23,19⟩

/-- equilibrium/proofs/262c.qx -/
def task34 : Prescription .r262 :=
  ⟨seed262[9]' (by decide +kernel),word34,covered34,twice
    (show Stable .r262 (rules262[9]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,784802863881,22,19⟩

/-- sparse22/branches/combo15.qx -/
def task56 : Prescription .r262 :=
  ⟨seed262[10]' (by decide +kernel),word56,covered56,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/dual11.qx -/
def task58 : Prescription .r262 :=
  ⟨seed262[11]' (by decide +kernel),word58,covered58,alone _ _,
   0,0,32,19⟩

/-- sparse22/branches/th1118.qx -/
def task83 : Prescription .r262 :=
  ⟨seed262[12]' (by decide +kernel),word83,covered83,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/th23.qx -/
def task84 : Prescription .r262 :=
  ⟨seed262[13]' (by decide +kernel),word84,covered84,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/cuts/fixed30.qx -/
def task88 : Prescription .r262 :=
  ⟨seed262[14]' (by decide +kernel),word88,covered88,twice
    (show Stable .r262 (rules262[18]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,302111313437506225,28,19⟩

/-- sparse22/end/nod24.qx -/
def task89 : Prescription .r262 :=
  ⟨seed262[15]' (by decide +kernel),word89,covered89,twice
    (show Stable .r262 (rules262[19]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,0,32,19⟩

/-- sparse22/end/nod5.qx -/
def task90 : Prescription .r262 :=
  ⟨seed262[16]' (by decide +kernel),word90,covered90,twice
    (show Stable .r262 (rules262[20]' (by decide +kernel)) perm262_1 from
      ⟨perm262_1_ok, Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,0,32,19⟩

/-- sparse22/named/a816.qx -/
def task101 : Prescription .r262 :=
  ⟨seed262[17]' (by decide +kernel),word101,covered101,alone _ _,
   461168601842738816,0,31,19⟩

/-- sparse22/named/a89.qx -/
def task102 : Prescription .r262 :=
  ⟨seed262[18]' (by decide +kernel),word102,covered102,alone _ _,
   450359962737050,0,26,19⟩

/-- sparse22/named/c1618.qx -/
def task105 : Prescription .r262 :=
  ⟨seed262[19]' (by decide +kernel),word105,covered105,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/named/c28.qx -/
def task106 : Prescription .r262 :=
  ⟨seed262[20]' (by decide +kernel),word106,covered106,alone _ _,
   450359962737050,0,26,19⟩

/-- sparse22/named/c311.qx -/
def task107 : Prescription .r262 :=
  ⟨seed262[21]' (by decide +kernel),word107,covered107,alone _ _,
   450359962737050,0,26,19⟩

/-- sparse22/named/c815.qx -/
def task108 : Prescription .r262 :=
  ⟨seed262[22]' (by decide +kernel),word108,covered108,alone _ _,
   450359962737050,0,26,19⟩

/-- continuation/rules/264-strong-a.qx -/
def task15 : Prescription .r264 :=
  ⟨seed264[0]' (by decide +kernel),word15,covered15,twice
    (show Stable .r264 (rules264[0]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,54771055190715889,28,19⟩

/-- continuation/rules/264-strong-b.qx -/
def task16 : Prescription .r264 :=
  ⟨seed264[1]' (by decide +kernel),word16,covered16,twice
    (show Stable .r264 (rules264[1]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,5463003552433956,28,19⟩

/-- continuation/rules/264-strong-c.qx -/
def task17 : Prescription .r264 :=
  ⟨seed264[2]' (by decide +kernel),word17,covered17,twice
    (show Stable .r264 (rules264[2]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,1369491480158518564,28,19⟩

/-- continuation/rules/264-strong-d.qx -/
def task18 : Prescription .r264 :=
  ⟨seed264[3]' (by decide +kernel),word18,covered18,twice
    (show Stable .r264 (rules264[3]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,4319424397739584,28,19⟩

/-- continuation/rules/264-strong-plus-17.qx -/
def task19 : Prescription .r264 :=
  ⟨seed264[4]' (by decide +kernel),word19,covered19,twice
    (show Stable .r264 (rules264[4]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,56746604906580681,25,19⟩

/-- continuation/rules/264-strong-plus-22.qx -/
def task20 : Prescription .r264 :=
  ⟨seed264[5]' (by decide +kernel),word20,covered20,twice
    (show Stable .r264 (rules264[5]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,81184629637455556,25,19⟩

/-- continuation/rules/264-strong-plus-31.qx -/
def task21 : Prescription .r264 :=
  ⟨seed264[6]' (by decide +kernel),word21,covered21,twice
    (show Stable .r264 (rules264[6]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,427140474917783104,28,19⟩

/-- continuation/rules/264-strong-plus-4.qx -/
def task22 : Prescription .r264 :=
  ⟨seed264[7]' (by decide +kernel),word22,covered22,twice
    (show Stable .r264 (rules264[7]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,13906642184986329,25,19⟩

/-- double22/hi8.qx -/
def task26 : Prescription .r264 :=
  ⟨seed264[8]' (by decide +kernel),word26,covered26,alone _ _,
   0,0,30,17⟩

/-- double22/lo8.qx -/
def task27 : Prescription .r264 :=
  ⟨seed264[9]' (by decide +kernel),word27,covered27,alone _ _,
   0,0,30,17⟩

/-- equilibrium/proofs/264a.qx -/
def task35 : Prescription .r264 :=
  ⟨seed264[10]' (by decide +kernel),word35,covered35,twice
    (show Stable .r264 (rules264[12]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,3135467025625,23,19⟩

/-- equilibrium/proofs/264b.qx -/
def task36 : Prescription .r264 :=
  ⟨seed264[11]' (by decide +kernel),word36,covered36,twice
    (show Stable .r264 (rules264[13]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,8027469891841,23,19⟩

/-- equilibrium/proofs/264c.qx -/
def task37 : Prescription .r264 :=
  ⟨seed264[12]' (by decide +kernel),word37,covered37,twice
    (show Stable .r264 (rules264[14]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,3610741038025,23,19⟩

/-- equilibrium/proofs/264d.qx -/
def task38 : Prescription .r264 :=
  ⟨seed264[13]' (by decide +kernel),word38,covered38,twice
    (show Stable .r264 (rules264[15]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,169485620311533969,31,19⟩

/-- finish22/proofs/L06.qx -/
def task41 : Prescription .r264 :=
  ⟨seed264[14]' (by decide +kernel),word41,covered41,twice
    (show Stable .r264 (rules264[16]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,0,32,19⟩

/-- finish22/proofs/M06.qx -/
def task42 : Prescription .r264 :=
  ⟨seed264[15]' (by decide +kernel),word42,covered42,alone _ _,
   0,0,32,19⟩

/-- finish22/proofs/hh8.qx -/
def task43 : Prescription .r264 :=
  ⟨seed264[16]' (by decide +kernel),word43,covered43,twice
    (show Stable .r264 (rules264[19]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,0,32,19⟩

/-- finish22/proofs/hi.qx -/
def task44 : Prescription .r264 :=
  ⟨seed264[17]' (by decide +kernel),word44,covered44,twice
    (show Stable .r264 (rules264[20]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,0,32,19⟩

/-- finish22/proofs/mm0.qx -/
def task45 : Prescription .r264 :=
  ⟨seed264[18]' (by decide +kernel),word45,covered45,alone _ _,
   0,0,32,19⟩

/-- finish22/proofs/mm1.qx -/
def task46 : Prescription .r264 :=
  ⟨seed264[19]' (by decide +kernel),word46,covered46,alone _ _,
   0,0,32,19⟩

/-- finish22/proofs/mm2.qx -/
def task47 : Prescription .r264 :=
  ⟨seed264[20]' (by decide +kernel),word47,covered47,alone _ _,
   0,0,32,19⟩

/-- finish22/proofs/mm3.qx -/
def task48 : Prescription .r264 :=
  ⟨seed264[21]' (by decide +kernel),word48,covered48,alone _ _,
   0,0,32,19⟩

/-- sparse22/branches/alone0.qx -/
def task54 : Prescription .r264 :=
  ⟨seed264[22]' (by decide +kernel),word54,covered54,alone _ _,
   2767011611056432640,0,32,19⟩

/-- sparse22/branches/alone1.qx -/
def task55 : Prescription .r264 :=
  ⟨seed264[23]' (by decide +kernel),word55,covered55,alone _ _,
   2767011611056432640,0,32,19⟩

/-- sparse22/branches/corner.qx -/
def task57 : Prescription .r264 :=
  ⟨seed264[24]' (by decide +kernel),word57,covered57,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/exact0.qx -/
def task59 : Prescription .r264 :=
  ⟨seed264[25]' (by decide +kernel),word59,covered59,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/exact1.qx -/
def task60 : Prescription .r264 :=
  ⟨seed264[26]' (by decide +kernel),word60,covered60,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/exact2.qx -/
def task61 : Prescription .r264 :=
  ⟨seed264[27]' (by decide +kernel),word61,covered61,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/exact3.qx -/
def task62 : Prescription .r264 :=
  ⟨seed264[28]' (by decide +kernel),word62,covered62,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/exact4.qx -/
def task63 : Prescription .r264 :=
  ⟨seed264[29]' (by decide +kernel),word63,covered63,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/full1.qx -/
def task64 : Prescription .r264 :=
  ⟨seed264[30]' (by decide +kernel),word64,covered64,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/full3.qx -/
def task65 : Prescription .r264 :=
  ⟨seed264[31]' (by decide +kernel),word65,covered65,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/full4.qx -/
def task66 : Prescription .r264 :=
  ⟨seed264[32]' (by decide +kernel),word66,covered66,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/left0.qx -/
def task68 : Prescription .r264 :=
  ⟨seed264[33]' (by decide +kernel),word68,covered68,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/left3.qx -/
def task69 : Prescription .r264 :=
  ⟨seed264[34]' (by decide +kernel),word69,covered69,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/lift5.qx -/
def task70 : Prescription .r264 :=
  ⟨seed264[35]' (by decide +kernel),word70,covered70,alone _ _,
   217606647530633243394048,0,40,19⟩

/-- sparse22/branches/lift6.qx -/
def task71 : Prescription .r264 :=
  ⟨seed264[36]' (by decide +kernel),word71,covered71,alone _ _,
   205517389334486974464000,0,40,19⟩

/-- sparse22/branches/onlyA.qx -/
def task78 : Prescription .r264 :=
  ⟨seed264[37]' (by decide +kernel),word78,covered78,alone _ _,
   129983704124964924054044672,0,44,19⟩

/-- sparse22/cuts/fixed21.qx -/
def task87 : Prescription .r264 :=
  ⟨seed264[38]' (by decide +kernel),word87,covered87,twice
    (show Stable .r264 (rules264[61]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,49704435570247056,28,19⟩

/-- sparse22/further/both16.qx -/
def task91 : Prescription .r264 :=
  ⟨seed264[39]' (by decide +kernel),word91,covered91,twice
    (show Stable .r264 (rules264[62]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,1245916870603547996437609,40,19⟩

/-- sparse22/further/both5.qx -/
def task92 : Prescription .r264 :=
  ⟨seed264[40]' (by decide +kernel),word92,covered92,twice
    (show Stable .r264 (rules264[63]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,3494278048544611344,30,19⟩

/-- sparse22/further/max14.qx -/
def task93 : Prescription .r264 :=
  ⟨seed264[41]' (by decide +kernel),word93,covered93,twice
    (show Stable .r264 (rules264[64]' (by decide +kernel)) perm264_1 from
      ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,85426058675897956,28,19⟩

/-- sparse22/further/w03.qx -/
def task97 : Prescription .r264 :=
  ⟨seed264[42]' (by decide +kernel),word97,covered97,alone _ _,
   115292150460684704,0,30,19⟩

/-- sparse22/named/a02.qx -/
def task98 : Prescription .r264 :=
  ⟨seed264[43]' (by decide +kernel),word98,covered98,alone _ _,
   450359962737050,0,26,19⟩

/-- sparse22/named/a18.qx -/
def task99 : Prescription .r264 :=
  ⟨seed264[44]' (by decide +kernel),word99,covered99,alone _ _,
   461168601842738816,0,31,19⟩

/-- sparse22/named/a28.qx -/
def task100 : Prescription .r264 :=
  ⟨seed264[45]' (by decide +kernel),word100,covered100,alone _ _,
   450359962737050,0,26,19⟩

/-- sparse22/named/a89b.qx -/
def task103 : Prescription .r264 :=
  ⟨seed264[46]' (by decide +kernel),word103,covered103,alone _ _,
   450359962737050,0,26,19⟩

/-- sparse22/named/a910.qx -/
def task104 : Prescription .r264 :=
  ⟨seed264[47]' (by decide +kernel),word104,covered104,alone _ _,
   450359962737050,0,26,19⟩

/-- sparse22/named/c916.qx -/
def task109 : Prescription .r264 :=
  ⟨seed264[48]' (by decide +kernel),word109,covered109,alone _ _,
   1844674407370955264,0,32,19⟩

/-- continuation/pack/454.qx -/
def task3 : Prescription .r454 :=
  ⟨seed454[0]' (by decide +kernel),word3,covered3,alone _ _,
   0,0,23,19⟩

/-- close455/455.qx -/
def task0 : Prescription .r455 :=
  ⟨seed455[0]' (by decide +kernel),word0,covered0,twice
    (show Stable .r455 (rules455[0]' (by decide +kernel)) perm455_1 from
      ⟨perm455_1_ok, Indexed.correct perm455_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,0,32,19⟩

/-- continuation/rules/455-strong-plus-10.qx -/
def task23 : Prescription .r455 :=
  ⟨seed455[1]' (by decide +kernel),word23,covered23,twice
    (show Stable .r455 (rules455[1]' (by decide +kernel)) perm455_1 from
      ⟨perm455_1_ok, Indexed.correct perm455_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,1709816132105929,28,19⟩

/-- continuation/rules/455-strong-plus-15.qx -/
def task24 : Prescription .r455 :=
  ⟨seed455[2]' (by decide +kernel),word24,covered24,twice
    (show Stable .r455 (rules455[2]' (by decide +kernel)) perm455_1 from
      ⟨perm455_1_ok, Indexed.correct perm455_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,23880843386049841,28,19⟩

/-- continuation/rules/455-strong.qx -/
def task25 : Prescription .r455 :=
  ⟨seed455[3]' (by decide +kernel),word25,covered25,twice
    (show Stable .r455 (rules455[3]' (by decide +kernel)) perm455_1 from
      ⟨perm455_1_ok, Indexed.correct perm455_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,1227841896330625,28,19⟩

/-- equilibrium/proofs/455a.qx -/
def task39 : Prescription .r455 :=
  ⟨seed455[4]' (by decide +kernel),word39,covered39,twice
    (show Stable .r455 (rules455[4]' (by decide +kernel)) perm455_1 from
      ⟨perm455_1_ok, Indexed.correct perm455_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,26654400584100,25,19⟩

/-- equilibrium/proofs/455b.qx -/
def task40 : Prescription .r455 :=
  ⟨seed455[5]' (by decide +kernel),word40,covered40,twice
    (show Stable .r455 (rules455[5]' (by decide +kernel)) perm455_1 from
      ⟨perm455_1_ok, Indexed.correct perm455_1_stamps (by unfold Indexed; decide +kernel)⟩),
   0,77136854094859729,31,19⟩

/-- geometry/proofs/5997.qx -/
def task50 : Prescription .r5997 :=
  ⟨seed5997[0]' (by decide +kernel),word50,covered50,alone _ _,
   0,0,25,19⟩

/-- geometry/proofs/10154.qx -/
def task49 : Prescription .r10154 :=
  ⟨seed10154[0]' (by decide +kernel),word49,covered49,alone _ _,
   0,0,23,19⟩

/-- continuation/pack/12272.qx -/
def task2 : Prescription .r12272 :=
  ⟨seed12272[0]' (by decide +kernel),word2,covered2,alone _ _,
   0,0,31,19⟩

/-- continuation/rules/12279-four.qx -/
def task4 : Prescription .r12279 :=
  ⟨seed12279[0]' (by decide +kernel),word4,covered4,four
    (show Stable .r12279 (rules12279[0]' (by decide +kernel)) perm12279_1 from
      ⟨perm12279_1_ok, Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[0]' (by decide +kernel)) perm12279_2 from
      ⟨perm12279_2_ok, Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[0]' (by decide +kernel)) perm12279_3 from
      ⟨perm12279_3_ok, Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel)⟩),
   0,189204220620493225,28,19⟩

/-- continuation/rules/12279-strong-a.qx -/
def task5 : Prescription .r12279 :=
  ⟨seed12279[1]' (by decide +kernel),word5,covered5,four
    (show Stable .r12279 (rules12279[1]' (by decide +kernel)) perm12279_1 from
      ⟨perm12279_1_ok, Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[1]' (by decide +kernel)) perm12279_2 from
      ⟨perm12279_2_ok, Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[1]' (by decide +kernel)) perm12279_3 from
      ⟨perm12279_3_ok, Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel)⟩),
   0,2868010779731344,28,19⟩

/-- continuation/rules/12279-strong-b.qx -/
def task6 : Prescription .r12279 :=
  ⟨seed12279[2]' (by decide +kernel),word6,covered6,four
    (show Stable .r12279 (rules12279[2]' (by decide +kernel)) perm12279_1 from
      ⟨perm12279_1_ok, Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[2]' (by decide +kernel)) perm12279_2 from
      ⟨perm12279_2_ok, Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[2]' (by decide +kernel)) perm12279_3 from
      ⟨perm12279_3_ok, Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel)⟩),
   0,2045890672899529,28,19⟩

/-- continuation/rules/12279-strong-c.qx -/
def task7 : Prescription .r12279 :=
  ⟨seed12279[3]' (by decide +kernel),word7,covered7,four
    (show Stable .r12279 (rules12279[3]' (by decide +kernel)) perm12279_1 from
      ⟨perm12279_1_ok, Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[3]' (by decide +kernel)) perm12279_2 from
      ⟨perm12279_2_ok, Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[3]' (by decide +kernel)) perm12279_3 from
      ⟨perm12279_3_ok, Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel)⟩),
   0,2723397069875329,28,19⟩

/-- equilibrium/proofs/12279a.qx -/
def task28 : Prescription .r12279 :=
  ⟨seed12279[4]' (by decide +kernel),word28,covered28,four
    (show Stable .r12279 (rules12279[4]' (by decide +kernel)) perm12279_1 from
      ⟨perm12279_1_ok, Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[4]' (by decide +kernel)) perm12279_2 from
      ⟨perm12279_2_ok, Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[4]' (by decide +kernel)) perm12279_3 from
      ⟨perm12279_3_ok, Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel)⟩),
   0,2752330770225,23,19⟩

/-- equilibrium/proofs/12279b.qx -/
def task29 : Prescription .r12279 :=
  ⟨seed12279[5]' (by decide +kernel),word29,covered29,four
    (show Stable .r12279 (rules12279[5]' (by decide +kernel)) perm12279_1 from
      ⟨perm12279_1_ok, Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[5]' (by decide +kernel)) perm12279_2 from
      ⟨perm12279_2_ok, Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[5]' (by decide +kernel)) perm12279_3 from
      ⟨perm12279_3_ok, Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel)⟩),
   0,144572367630625,26,19⟩

/-- equilibrium/proofs/12279c.qx -/
def task30 : Prescription .r12279 :=
  ⟨seed12279[6]' (by decide +kernel),word30,covered30,four
    (show Stable .r12279 (rules12279[6]' (by decide +kernel)) perm12279_1 from
      ⟨perm12279_1_ok, Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[6]' (by decide +kernel)) perm12279_2 from
      ⟨perm12279_2_ok, Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[6]' (by decide +kernel)) perm12279_3 from
      ⟨perm12279_3_ok, Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel)⟩),
   0,2311941537049,23,19⟩

/-- equilibrium/proofs/12279d.qx -/
def task31 : Prescription .r12279 :=
  ⟨seed12279[7]' (by decide +kernel),word31,covered31,four
    (show Stable .r12279 (rules12279[7]' (by decide +kernel)) perm12279_1 from
      ⟨perm12279_1_ok, Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[7]' (by decide +kernel)) perm12279_2 from
      ⟨perm12279_2_ok, Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[7]' (by decide +kernel)) perm12279_3 from
      ⟨perm12279_3_ok, Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel)⟩),
   0,146433668556484,26,19⟩

/-- inequalities/proofs/fix2d6.qx -/
def task51 : Prescription .r12279 :=
  ⟨seed12279[8]' (by decide +kernel),word51,covered51,alone _ _,
   630503947831870,0,26,19⟩

/-- inequalities/proofs/fix3.qx -/
def task52 : Prescription .r12279 :=
  ⟨seed12279[9]' (by decide +kernel),word52,covered52,alone _ _,
   450359962737050,0,26,19⟩

/-- inequalities/proofs/fix39.qx -/
def task53 : Prescription .r12279 :=
  ⟨seed12279[10]' (by decide +kernel),word53,covered53,alone _ _,
   2522015791327478,0,27,19⟩

/-- sparse22/branches/isolatedD.qx -/
def task67 : Prescription .r12279 :=
  ⟨seed12279[11]' (by decide +kernel),word67,covered67,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/liftS.qx -/
def task72 : Prescription .r12279 :=
  ⟨seed12279[12]' (by decide +kernel),word72,covered72,alone _ _,
   20116525638387430154305536,0,43,19⟩

/-- sparse22/branches/mix13-19.qx -/
def task73 : Prescription .r12279 :=
  ⟨seed12279[13]' (by decide +kernel),word73,covered73,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/mix6-13.qx -/
def task74 : Prescription .r12279 :=
  ⟨seed12279[14]' (by decide +kernel),word74,covered74,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/mix8-9.qx -/
def task75 : Prescription .r12279 :=
  ⟨seed12279[15]' (by decide +kernel),word75,covered75,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/mix9-10.qx -/
def task76 : Prescription .r12279 :=
  ⟨seed12279[16]' (by decide +kernel),word76,covered76,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/no19-21.qx -/
def task77 : Prescription .r12279 :=
  ⟨seed12279[17]' (by decide +kernel),word77,covered77,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/opp10.qx -/
def task79 : Prescription .r12279 :=
  ⟨seed12279[18]' (by decide +kernel),word79,covered79,twice
    (show Stable .r12279 (rules12279[48]' (by decide +kernel)) perm12279_3 from
      ⟨perm12279_3_ok, Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel)⟩),
   3022314549036572999680,0,37,19⟩

/-- sparse22/branches/site1.qx -/
def task80 : Prescription .r12279 :=
  ⟨seed12279[19]' (by decide +kernel),word80,covered80,twice
    (show Stable .r12279 (rules12279[50]' (by decide +kernel)) perm12279_1 from
      ⟨perm12279_1_ok, Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel)⟩),
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/site2.qx -/
def task81 : Prescription .r12279 :=
  ⟨seed12279[20]' (by decide +kernel),word81,covered81,twice
    (show Stable .r12279 (rules12279[52]' (by decide +kernel)) perm12279_2 from
      ⟨perm12279_2_ok, Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel)⟩),
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/site4.qx -/
def task82 : Prescription .r12279 :=
  ⟨seed12279[21]' (by decide +kernel),word82,covered82,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/branches/yes19-21.qx -/
def task85 : Prescription .r12279 :=
  ⟨seed12279[22]' (by decide +kernel),word85,covered85,alone _ _,
   1844674407370955264,0,32,19⟩

/-- sparse22/cuts/cent15.qx -/
def task86 : Prescription .r12279 :=
  ⟨seed12279[23]' (by decide +kernel),word86,covered86,four
    (show Stable .r12279 (rules12279[62]' (by decide +kernel)) perm12279_1 from
      ⟨perm12279_1_ok, Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[62]' (by decide +kernel)) perm12279_2 from
      ⟨perm12279_2_ok, Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel)⟩)
    (show Stable .r12279 (rules12279[62]' (by decide +kernel)) perm12279_3 from
      ⟨perm12279_3_ok, Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel)⟩),
   0,1883390570210304,28,19⟩

/-- sparse22/further/twin10-18.qx -/
def task94 : Prescription .r12279 :=
  ⟨seed12279[24]' (by decide +kernel),word94,covered94,twice
    (show Stable .r12279 (rules12279[63]' (by decide +kernel)) perm12279_3 from
      ⟨perm12279_3_ok, Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel)⟩),
   115292150460684704,0,30,19⟩

/-- sparse22/further/twin11-19.qx -/
def task95 : Prescription .r12279 :=
  ⟨seed12279[25]' (by decide +kernel),word95,covered95,twice
    (show Stable .r12279 (rules12279[65]' (by decide +kernel)) perm12279_1 from
      ⟨perm12279_1_ok, Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel)⟩),
   115292150460684704,0,30,19⟩

/-- sparse22/further/twin6-7.qx -/
def task96 : Prescription .r12279 :=
  ⟨seed12279[26]' (by decide +kernel),word96,covered96,twice
    (show Stable .r12279 (rules12279[67]' (by decide +kernel)) perm12279_2 from
      ⟨perm12279_2_ok, Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel)⟩),
   115292150460684704,0,30,19⟩

/-- continuation/joint/12280.qx -/
def task1 : Prescription .r12280 :=
  ⟨seed12280[0]' (by decide +kernel),word1,covered1,alone _ _,
   0,0,27,19⟩

def plans : (r : Row) → List (Prescription r)
  | .r262 => [task8, task9, task10, task11, task12, task13, task14, task32, task33, task34, task56, task58, task83, task84, task88, task89, task90, task101, task102, task105, task106, task107, task108]
  | .r264 => [task15, task16, task17, task18, task19, task20, task21, task22, task26, task27, task35, task36, task37, task38, task41, task42, task43, task44, task45, task46, task47, task48, task54, task55, task57, task59, task60, task61, task62, task63, task64, task65, task66, task68, task69, task70, task71, task78, task87, task91, task92, task93, task97, task98, task99, task100, task103, task104, task109]
  | .r454 => [task3]
  | .r455 => [task0, task23, task24, task25, task39, task40]
  | .r5997 => [task50]
  | .r10154 => [task49]
  | .r12272 => [task2]
  | .r12279 => [task4, task5, task6, task7, task28, task29, task30, task31, task51, task52, task53, task67, task72, task73, task74, task75, task76, task77, task79, task80, task81, task82, task85, task86, task94, task95, task96]
  | .r12280 => [task1]

theorem bind_orig : ∀ r : Row, (plans r).map Prescription.source = originals r
  | .r262 => rfl
  | .r264 => rfl
  | .r454 => rfl
  | .r455 => rfl
  | .r5997 => rfl
  | .r10154 => rfl
  | .r12272 => rfl
  | .r12279 => rfl
  | .r12280 => rfl

end T22.Moment.Interval
