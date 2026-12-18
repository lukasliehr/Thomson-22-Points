import T22.MomentIndex

/-! Explicit automorphisms of the final graphs reuse complete inequalities.
Each checked image covers the inserted, fixed and counted positions, including
every active cut. No global orbit enumeration is needed. -/
noncomputable section
namespace T22.Moment
open Endgame Census Rank.Labels
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000


def perm262_1 : Equiv.Perm Vertex where
  toFun := ![1, 0, 5, 6, 7, 2, 3, 4, 12, 13, 14, 15, 8, 9, 10, 11, 19, 20, 21, 16, 17, 18]
  invFun := ![1, 0, 5, 6, 7, 2, 3, 4, 12, 13, 14, 15, 8, 9, 10, 11, 19, 20, 21, 16, 17, 18]
  left_inv := show ∀ i : Vertex, (![1, 0, 5, 6, 7, 2, 3, 4, 12, 13, 14, 15, 8, 9, 10, 11, 19, 20, 21, 16, 17, 18] : Vertex → Vertex) ((![1, 0, 5, 6, 7, 2, 3, 4, 12, 13, 14, 15, 8, 9, 10, 11, 19, 20, 21, 16, 17, 18] : Vertex → Vertex) i) = i from by decide +kernel
  right_inv := show ∀ i : Vertex, (![1, 0, 5, 6, 7, 2, 3, 4, 12, 13, 14, 15, 8, 9, 10, 11, 19, 20, 21, 16, 17, 18] : Vertex → Vertex) ((![1, 0, 5, 6, 7, 2, 3, 4, 12, 13, 14, 15, 8, 9, 10, 11, 19, 20, 21, 16, 17, 18] : Vertex → Vertex) i) = i from by decide +kernel

theorem perm262_1_ok : Iso (graph .r262) (graph .r262) perm262_1 := by unfold Iso; decide +kernel

def perm262_1_indices : List ℕ := [0, 6, 7, 8, 5, 4, 1, 2, 3, 20, 17, 21, 22, 23, 24, 25, 26, 10, 28, 27, 9, 11, 12, 13, 14, 15, 16, 19, 18, 41, 38, 42, 43, 44, 45, 46, 47, 48, 30, 50, 49, 29, 31, 32, 33, 34, 35, 36, 37, 40, 39, 57, 58, 55, 59, 53, 56, 51, 52, 54]
theorem perm262_1_stamps : relabelOK mesh262 perm262_1 perm262_1_indices := by unfold relabelOK; decide +kernel

def seed262 : List (Seed .r262) := [
  ⟨⟨0, by decide +kernel⟩,receipt8,verified8⟩,
  ⟨⟨1, by decide +kernel⟩,receipt9,verified9⟩,
  ⟨⟨2, by decide +kernel⟩,receipt10,verified10⟩,
  ⟨⟨3, by decide +kernel⟩,receipt11,verified11⟩,
  ⟨⟨4, by decide +kernel⟩,receipt12,verified12⟩,
  ⟨⟨5, by decide +kernel⟩,receipt13,verified13⟩,
  ⟨⟨6, by decide +kernel⟩,receipt14,verified14⟩,
  ⟨⟨7, by decide +kernel⟩,receipt32,verified32⟩,
  ⟨⟨8, by decide +kernel⟩,receipt33,verified33⟩,
  ⟨⟨9, by decide +kernel⟩,receipt34,verified34⟩,
  ⟨⟨10, by decide +kernel⟩,receipt56,verified56⟩,
  ⟨⟨12, by decide +kernel⟩,receipt58,verified58⟩,
  ⟨⟨14, by decide +kernel⟩,receipt83,verified83⟩,
  ⟨⟨16, by decide +kernel⟩,receipt84,verified84⟩,
  ⟨⟨18, by decide +kernel⟩,receipt88,verified88⟩,
  ⟨⟨19, by decide +kernel⟩,receipt89,verified89⟩,
  ⟨⟨20, by decide +kernel⟩,receipt90,verified90⟩,
  ⟨⟨21, by decide +kernel⟩,receipt101,verified101⟩,
  ⟨⟨23, by decide +kernel⟩,receipt102,verified102⟩,
  ⟨⟨25, by decide +kernel⟩,receipt105,verified105⟩,
  ⟨⟨27, by decide +kernel⟩,receipt106,verified106⟩,
  ⟨⟨29, by decide +kernel⟩,receipt107,verified107⟩,
  ⟨⟨31, by decide +kernel⟩,receipt108,verified108⟩]

theorem hit262_11 : Normalizes seed262 (rules262[11]' (by decide +kernel)) :=
  take_image (s := seed262) 10 11 (by decide +kernel) (by decide +kernel)
    perm262_1 perm262_1_ok (Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel))

theorem hit262_13 : Normalizes seed262 (rules262[13]' (by decide +kernel)) :=
  take_image (s := seed262) 11 13 (by decide +kernel) (by decide +kernel)
    perm262_1 perm262_1_ok (Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel))

theorem hit262_15 : Normalizes seed262 (rules262[15]' (by decide +kernel)) :=
  take_image (s := seed262) 12 15 (by decide +kernel) (by decide +kernel)
    perm262_1 perm262_1_ok (Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel))

theorem hit262_17 : Normalizes seed262 (rules262[17]' (by decide +kernel)) :=
  take_image (s := seed262) 13 17 (by decide +kernel) (by decide +kernel)
    perm262_1 perm262_1_ok (Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel))

theorem hit262_22 : Normalizes seed262 (rules262[22]' (by decide +kernel)) :=
  take_image (s := seed262) 17 22 (by decide +kernel) (by decide +kernel)
    perm262_1 perm262_1_ok (Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel))

theorem hit262_24 : Normalizes seed262 (rules262[24]' (by decide +kernel)) :=
  take_image (s := seed262) 18 24 (by decide +kernel) (by decide +kernel)
    perm262_1 perm262_1_ok (Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel))

theorem hit262_26 : Normalizes seed262 (rules262[26]' (by decide +kernel)) :=
  take_image (s := seed262) 19 26 (by decide +kernel) (by decide +kernel)
    perm262_1 perm262_1_ok (Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel))

theorem hit262_28 : Normalizes seed262 (rules262[28]' (by decide +kernel)) :=
  take_image (s := seed262) 20 28 (by decide +kernel) (by decide +kernel)
    perm262_1 perm262_1_ok (Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel))

theorem hit262_30 : Normalizes seed262 (rules262[30]' (by decide +kernel)) :=
  take_image (s := seed262) 21 30 (by decide +kernel) (by decide +kernel)
    perm262_1 perm262_1_ok (Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel))

theorem hit262_32 : Normalizes seed262 (rules262[32]' (by decide +kernel)) :=
  take_image (s := seed262) 22 32 (by decide +kernel) (by decide +kernel)
    perm262_1 perm262_1_ok (Indexed.correct perm262_1_stamps (by unfold Indexed; decide +kernel))

theorem reuse262 : Covers seed262 rules262 :=
  Covers.cons (take_base (s := seed262) 0 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 1 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 2 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 3 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 4 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 5 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 6 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 7 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 8 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 9 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 10 (by decide +kernel)) <|
  Covers.cons (hit262_11) <|
  Covers.cons (take_base (s := seed262) 11 (by decide +kernel)) <|
  Covers.cons (hit262_13) <|
  Covers.cons (take_base (s := seed262) 12 (by decide +kernel)) <|
  Covers.cons (hit262_15) <|
  Covers.cons (take_base (s := seed262) 13 (by decide +kernel)) <|
  Covers.cons (hit262_17) <|
  Covers.cons (take_base (s := seed262) 14 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 15 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 16 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed262) 17 (by decide +kernel)) <|
  Covers.cons (hit262_22) <|
  Covers.cons (take_base (s := seed262) 18 (by decide +kernel)) <|
  Covers.cons (hit262_24) <|
  Covers.cons (take_base (s := seed262) 19 (by decide +kernel)) <|
  Covers.cons (hit262_26) <|
  Covers.cons (take_base (s := seed262) 20 (by decide +kernel)) <|
  Covers.cons (hit262_28) <|
  Covers.cons (take_base (s := seed262) 21 (by decide +kernel)) <|
  Covers.cons (hit262_30) <|
  Covers.cons (take_base (s := seed262) 22 (by decide +kernel)) <|
  Covers.cons (hit262_32) <|
  Covers.nil


def perm264_1 : Equiv.Perm Vertex where
  toFun := ![13, 14, 20, 19, 12, 5, 6, 7, 15, 21, 18, 11, 4, 0, 1, 8, 16, 17, 10, 3, 2, 9]
  invFun := ![13, 14, 20, 19, 12, 5, 6, 7, 15, 21, 18, 11, 4, 0, 1, 8, 16, 17, 10, 3, 2, 9]
  left_inv := show ∀ i : Vertex, (![13, 14, 20, 19, 12, 5, 6, 7, 15, 21, 18, 11, 4, 0, 1, 8, 16, 17, 10, 3, 2, 9] : Vertex → Vertex) ((![13, 14, 20, 19, 12, 5, 6, 7, 15, 21, 18, 11, 4, 0, 1, 8, 16, 17, 10, 3, 2, 9] : Vertex → Vertex) i) = i from by decide +kernel
  right_inv := show ∀ i : Vertex, (![13, 14, 20, 19, 12, 5, 6, 7, 15, 21, 18, 11, 4, 0, 1, 8, 16, 17, 10, 3, 2, 9] : Vertex → Vertex) ((![13, 14, 20, 19, 12, 5, 6, 7, 15, 21, 18, 11, 4, 0, 1, 8, 16, 17, 10, 3, 2, 9] : Vertex → Vertex) i) = i from by decide +kernel

theorem perm264_1_ok : Iso (graph .r264) (graph .r264) perm264_1 := by unfold Iso; decide +kernel

def perm264_1_indices : List ℕ := [43, 45, 44, 41, 22, 24, 47, 25, 27, 46, 57, 49, 59, 42, 58, 55, 40, 21, 38, 19, 20, 17, 4, 23, 5, 7, 28, 8, 26, 50, 30, 48, 56, 52, 54, 39, 53, 37, 18, 35, 16, 3, 13, 0, 2, 1, 9, 6, 31, 11, 29, 51, 33, 36, 34, 15, 32, 10, 14, 12, 61, 60, 66, 67, 68, 69, 62, 63, 64, 65]
theorem perm264_1_stamps : relabelOK mesh264 perm264_1 perm264_1_indices := by unfold relabelOK; decide +kernel

def seed264 : List (Seed .r264) := [
  ⟨⟨0, by decide +kernel⟩,receipt15,verified15⟩,
  ⟨⟨1, by decide +kernel⟩,receipt16,verified16⟩,
  ⟨⟨2, by decide +kernel⟩,receipt17,verified17⟩,
  ⟨⟨3, by decide +kernel⟩,receipt18,verified18⟩,
  ⟨⟨4, by decide +kernel⟩,receipt19,verified19⟩,
  ⟨⟨5, by decide +kernel⟩,receipt20,verified20⟩,
  ⟨⟨6, by decide +kernel⟩,receipt21,verified21⟩,
  ⟨⟨7, by decide +kernel⟩,receipt22,verified22⟩,
  ⟨⟨8, by decide +kernel⟩,receipt26,verified26⟩,
  ⟨⟨10, by decide +kernel⟩,receipt27,verified27⟩,
  ⟨⟨12, by decide +kernel⟩,receipt35,verified35⟩,
  ⟨⟨13, by decide +kernel⟩,receipt36,verified36⟩,
  ⟨⟨14, by decide +kernel⟩,receipt37,verified37⟩,
  ⟨⟨15, by decide +kernel⟩,receipt38,verified38⟩,
  ⟨⟨16, by decide +kernel⟩,receipt41,verified41⟩,
  ⟨⟨17, by decide +kernel⟩,receipt42,verified42⟩,
  ⟨⟨19, by decide +kernel⟩,receipt43,verified43⟩,
  ⟨⟨20, by decide +kernel⟩,receipt44,verified44⟩,
  ⟨⟨21, by decide +kernel⟩,receipt45,verified45⟩,
  ⟨⟨23, by decide +kernel⟩,receipt46,verified46⟩,
  ⟨⟨25, by decide +kernel⟩,receipt47,verified47⟩,
  ⟨⟨27, by decide +kernel⟩,receipt48,verified48⟩,
  ⟨⟨29, by decide +kernel⟩,receipt54,verified54⟩,
  ⟨⟨31, by decide +kernel⟩,receipt55,verified55⟩,
  ⟨⟨33, by decide +kernel⟩,receipt57,verified57⟩,
  ⟨⟨35, by decide +kernel⟩,receipt59,verified59⟩,
  ⟨⟨37, by decide +kernel⟩,receipt60,verified60⟩,
  ⟨⟨39, by decide +kernel⟩,receipt61,verified61⟩,
  ⟨⟨41, by decide +kernel⟩,receipt62,verified62⟩,
  ⟨⟨43, by decide +kernel⟩,receipt63,verified63⟩,
  ⟨⟨45, by decide +kernel⟩,receipt64,verified64⟩,
  ⟨⟨47, by decide +kernel⟩,receipt65,verified65⟩,
  ⟨⟨49, by decide +kernel⟩,receipt66,verified66⟩,
  ⟨⟨51, by decide +kernel⟩,receipt68,verified68⟩,
  ⟨⟨53, by decide +kernel⟩,receipt69,verified69⟩,
  ⟨⟨55, by decide +kernel⟩,receipt70,verified70⟩,
  ⟨⟨57, by decide +kernel⟩,receipt71,verified71⟩,
  ⟨⟨59, by decide +kernel⟩,receipt78,verified78⟩,
  ⟨⟨61, by decide +kernel⟩,receipt87,verified87⟩,
  ⟨⟨62, by decide +kernel⟩,receipt91,verified91⟩,
  ⟨⟨63, by decide +kernel⟩,receipt92,verified92⟩,
  ⟨⟨64, by decide +kernel⟩,receipt93,verified93⟩,
  ⟨⟨65, by decide +kernel⟩,receipt97,verified97⟩,
  ⟨⟨67, by decide +kernel⟩,receipt98,verified98⟩,
  ⟨⟨69, by decide +kernel⟩,receipt99,verified99⟩,
  ⟨⟨71, by decide +kernel⟩,receipt100,verified100⟩,
  ⟨⟨73, by decide +kernel⟩,receipt103,verified103⟩,
  ⟨⟨75, by decide +kernel⟩,receipt104,verified104⟩,
  ⟨⟨77, by decide +kernel⟩,receipt109,verified109⟩]

theorem hit264_9 : Normalizes seed264 (rules264[9]' (by decide +kernel)) :=
  take_image (s := seed264) 8 9 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_11 : Normalizes seed264 (rules264[11]' (by decide +kernel)) :=
  take_image (s := seed264) 9 11 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_18 : Normalizes seed264 (rules264[18]' (by decide +kernel)) :=
  take_image (s := seed264) 15 18 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_22 : Normalizes seed264 (rules264[22]' (by decide +kernel)) :=
  take_image (s := seed264) 18 22 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_24 : Normalizes seed264 (rules264[24]' (by decide +kernel)) :=
  take_image (s := seed264) 19 24 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_26 : Normalizes seed264 (rules264[26]' (by decide +kernel)) :=
  take_image (s := seed264) 20 26 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_28 : Normalizes seed264 (rules264[28]' (by decide +kernel)) :=
  take_image (s := seed264) 21 28 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_30 : Normalizes seed264 (rules264[30]' (by decide +kernel)) :=
  take_image (s := seed264) 22 30 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_32 : Normalizes seed264 (rules264[32]' (by decide +kernel)) :=
  take_image (s := seed264) 23 32 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_34 : Normalizes seed264 (rules264[34]' (by decide +kernel)) :=
  take_image (s := seed264) 24 34 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_36 : Normalizes seed264 (rules264[36]' (by decide +kernel)) :=
  take_image (s := seed264) 25 36 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_38 : Normalizes seed264 (rules264[38]' (by decide +kernel)) :=
  take_image (s := seed264) 26 38 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_40 : Normalizes seed264 (rules264[40]' (by decide +kernel)) :=
  take_image (s := seed264) 27 40 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_42 : Normalizes seed264 (rules264[42]' (by decide +kernel)) :=
  take_image (s := seed264) 28 42 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_44 : Normalizes seed264 (rules264[44]' (by decide +kernel)) :=
  take_image (s := seed264) 29 44 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_46 : Normalizes seed264 (rules264[46]' (by decide +kernel)) :=
  take_image (s := seed264) 30 46 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_48 : Normalizes seed264 (rules264[48]' (by decide +kernel)) :=
  take_image (s := seed264) 31 48 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_50 : Normalizes seed264 (rules264[50]' (by decide +kernel)) :=
  take_image (s := seed264) 32 50 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_52 : Normalizes seed264 (rules264[52]' (by decide +kernel)) :=
  take_image (s := seed264) 33 52 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_54 : Normalizes seed264 (rules264[54]' (by decide +kernel)) :=
  take_image (s := seed264) 34 54 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_56 : Normalizes seed264 (rules264[56]' (by decide +kernel)) :=
  take_image (s := seed264) 35 56 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_58 : Normalizes seed264 (rules264[58]' (by decide +kernel)) :=
  take_image (s := seed264) 36 58 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_60 : Normalizes seed264 (rules264[60]' (by decide +kernel)) :=
  take_image (s := seed264) 37 60 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_66 : Normalizes seed264 (rules264[66]' (by decide +kernel)) :=
  take_image (s := seed264) 42 66 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_68 : Normalizes seed264 (rules264[68]' (by decide +kernel)) :=
  take_image (s := seed264) 43 68 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_70 : Normalizes seed264 (rules264[70]' (by decide +kernel)) :=
  take_image (s := seed264) 44 70 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_72 : Normalizes seed264 (rules264[72]' (by decide +kernel)) :=
  take_image (s := seed264) 45 72 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_74 : Normalizes seed264 (rules264[74]' (by decide +kernel)) :=
  take_image (s := seed264) 46 74 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_76 : Normalizes seed264 (rules264[76]' (by decide +kernel)) :=
  take_image (s := seed264) 47 76 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem hit264_78 : Normalizes seed264 (rules264[78]' (by decide +kernel)) :=
  take_image (s := seed264) 48 78 (by decide +kernel) (by decide +kernel)
    perm264_1 perm264_1_ok (Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel))

theorem reuse264 : Covers seed264 rules264 :=
  Covers.cons (take_base (s := seed264) 0 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 1 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 2 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 3 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 4 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 5 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 6 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 7 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 8 (by decide +kernel)) <|
  Covers.cons (hit264_9) <|
  Covers.cons (take_base (s := seed264) 9 (by decide +kernel)) <|
  Covers.cons (hit264_11) <|
  Covers.cons (take_base (s := seed264) 10 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 11 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 12 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 13 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 14 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 15 (by decide +kernel)) <|
  Covers.cons (hit264_18) <|
  Covers.cons (take_base (s := seed264) 16 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 17 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 18 (by decide +kernel)) <|
  Covers.cons (hit264_22) <|
  Covers.cons (take_base (s := seed264) 19 (by decide +kernel)) <|
  Covers.cons (hit264_24) <|
  Covers.cons (take_base (s := seed264) 20 (by decide +kernel)) <|
  Covers.cons (hit264_26) <|
  Covers.cons (take_base (s := seed264) 21 (by decide +kernel)) <|
  Covers.cons (hit264_28) <|
  Covers.cons (take_base (s := seed264) 22 (by decide +kernel)) <|
  Covers.cons (hit264_30) <|
  Covers.cons (take_base (s := seed264) 23 (by decide +kernel)) <|
  Covers.cons (hit264_32) <|
  Covers.cons (take_base (s := seed264) 24 (by decide +kernel)) <|
  Covers.cons (hit264_34) <|
  Covers.cons (take_base (s := seed264) 25 (by decide +kernel)) <|
  Covers.cons (hit264_36) <|
  Covers.cons (take_base (s := seed264) 26 (by decide +kernel)) <|
  Covers.cons (hit264_38) <|
  Covers.cons (take_base (s := seed264) 27 (by decide +kernel)) <|
  Covers.cons (hit264_40) <|
  Covers.cons (take_base (s := seed264) 28 (by decide +kernel)) <|
  Covers.cons (hit264_42) <|
  Covers.cons (take_base (s := seed264) 29 (by decide +kernel)) <|
  Covers.cons (hit264_44) <|
  Covers.cons (take_base (s := seed264) 30 (by decide +kernel)) <|
  Covers.cons (hit264_46) <|
  Covers.cons (take_base (s := seed264) 31 (by decide +kernel)) <|
  Covers.cons (hit264_48) <|
  Covers.cons (take_base (s := seed264) 32 (by decide +kernel)) <|
  Covers.cons (hit264_50) <|
  Covers.cons (take_base (s := seed264) 33 (by decide +kernel)) <|
  Covers.cons (hit264_52) <|
  Covers.cons (take_base (s := seed264) 34 (by decide +kernel)) <|
  Covers.cons (hit264_54) <|
  Covers.cons (take_base (s := seed264) 35 (by decide +kernel)) <|
  Covers.cons (hit264_56) <|
  Covers.cons (take_base (s := seed264) 36 (by decide +kernel)) <|
  Covers.cons (hit264_58) <|
  Covers.cons (take_base (s := seed264) 37 (by decide +kernel)) <|
  Covers.cons (hit264_60) <|
  Covers.cons (take_base (s := seed264) 38 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 39 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 40 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 41 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed264) 42 (by decide +kernel)) <|
  Covers.cons (hit264_66) <|
  Covers.cons (take_base (s := seed264) 43 (by decide +kernel)) <|
  Covers.cons (hit264_68) <|
  Covers.cons (take_base (s := seed264) 44 (by decide +kernel)) <|
  Covers.cons (hit264_70) <|
  Covers.cons (take_base (s := seed264) 45 (by decide +kernel)) <|
  Covers.cons (hit264_72) <|
  Covers.cons (take_base (s := seed264) 46 (by decide +kernel)) <|
  Covers.cons (hit264_74) <|
  Covers.cons (take_base (s := seed264) 47 (by decide +kernel)) <|
  Covers.cons (hit264_76) <|
  Covers.cons (take_base (s := seed264) 48 (by decide +kernel)) <|
  Covers.cons (hit264_78) <|
  Covers.nil

def seed454 : List (Seed .r454) := [
  ⟨⟨0, by decide +kernel⟩,receipt3,verified3⟩]

theorem reuse454 : Covers seed454 rules454 :=
  Covers.cons (take_base (s := seed454) 0 (by decide +kernel)) <|
  Covers.nil

def seed455 : List (Seed .r455) := [
  ⟨⟨0, by decide +kernel⟩,receipt0,verified0⟩,
  ⟨⟨1, by decide +kernel⟩,receipt23,verified23⟩,
  ⟨⟨2, by decide +kernel⟩,receipt24,verified24⟩,
  ⟨⟨3, by decide +kernel⟩,receipt25,verified25⟩,
  ⟨⟨4, by decide +kernel⟩,receipt39,verified39⟩,
  ⟨⟨5, by decide +kernel⟩,receipt40,verified40⟩]

theorem reuse455 : Covers seed455 rules455 :=
  Covers.cons (take_base (s := seed455) 0 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed455) 1 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed455) 2 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed455) 3 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed455) 4 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed455) 5 (by decide +kernel)) <|
  Covers.nil

def seed5997 : List (Seed .r5997) := [
  ⟨⟨0, by decide +kernel⟩,receipt50,verified50⟩]

theorem reuse5997 : Covers seed5997 rules5997 :=
  Covers.cons (take_base (s := seed5997) 0 (by decide +kernel)) <|
  Covers.nil

def seed10154 : List (Seed .r10154) := [
  ⟨⟨0, by decide +kernel⟩,receipt49,verified49⟩]

theorem reuse10154 : Covers seed10154 rules10154 :=
  Covers.cons (take_base (s := seed10154) 0 (by decide +kernel)) <|
  Covers.nil

def seed12272 : List (Seed .r12272) := [
  ⟨⟨0, by decide +kernel⟩,receipt2,verified2⟩]

theorem reuse12272 : Covers seed12272 rules12272 :=
  Covers.cons (take_base (s := seed12272) 0 (by decide +kernel)) <|
  Covers.nil


def perm12279_1 : Equiv.Perm Vertex where
  toFun := ![4, 11, 12, 5, 0, 3, 10, 18, 19, 13, 6, 1, 2, 9, 17, 21, 20, 14, 7, 8, 16, 15]
  invFun := ![4, 11, 12, 5, 0, 3, 10, 18, 19, 13, 6, 1, 2, 9, 17, 21, 20, 14, 7, 8, 16, 15]
  left_inv := show ∀ i : Vertex, (![4, 11, 12, 5, 0, 3, 10, 18, 19, 13, 6, 1, 2, 9, 17, 21, 20, 14, 7, 8, 16, 15] : Vertex → Vertex) ((![4, 11, 12, 5, 0, 3, 10, 18, 19, 13, 6, 1, 2, 9, 17, 21, 20, 14, 7, 8, 16, 15] : Vertex → Vertex) i) = i from by decide +kernel
  right_inv := show ∀ i : Vertex, (![4, 11, 12, 5, 0, 3, 10, 18, 19, 13, 6, 1, 2, 9, 17, 21, 20, 14, 7, 8, 16, 15] : Vertex → Vertex) ((![4, 11, 12, 5, 0, 3, 10, 18, 19, 13, 6, 1, 2, 9, 17, 21, 20, 14, 7, 8, 16, 15] : Vertex → Vertex) i) = i from by decide +kernel

theorem perm12279_1_ok : Iso (graph .r12279) (graph .r12279) perm12279_1 := by unfold Iso; decide +kernel

def perm12279_1_indices : List ℕ := [18, 19, 16, 3, 13, 17, 38, 35, 39, 40, 21, 42, 41, 4, 22, 20, 2, 5, 0, 1, 15, 10, 14, 37, 32, 36, 55, 53, 56, 44, 58, 57, 24, 45, 43, 7, 25, 23, 6, 8, 9, 12, 11, 34, 29, 33, 54, 51, 59, 52, 50, 47, 49, 27, 46, 26, 28, 31, 30, 48]
theorem perm12279_1_stamps : relabelOK mesh12279 perm12279_1 perm12279_1_indices := by unfold relabelOK; decide +kernel


def perm12279_2 : Equiv.Perm Vertex where
  toFun := ![15, 7, 14, 20, 21, 16, 8, 1, 6, 13, 19, 18, 17, 9, 2, 0, 5, 12, 11, 10, 3, 4]
  invFun := ![15, 7, 14, 20, 21, 16, 8, 1, 6, 13, 19, 18, 17, 9, 2, 0, 5, 12, 11, 10, 3, 4]
  left_inv := show ∀ i : Vertex, (![15, 7, 14, 20, 21, 16, 8, 1, 6, 13, 19, 18, 17, 9, 2, 0, 5, 12, 11, 10, 3, 4] : Vertex → Vertex) ((![15, 7, 14, 20, 21, 16, 8, 1, 6, 13, 19, 18, 17, 9, 2, 0, 5, 12, 11, 10, 3, 4] : Vertex → Vertex) i) = i from by decide +kernel
  right_inv := show ∀ i : Vertex, (![15, 7, 14, 20, 21, 16, 8, 1, 6, 13, 19, 18, 17, 9, 2, 0, 5, 12, 11, 10, 3, 4] : Vertex → Vertex) ((![15, 7, 14, 20, 21, 16, 8, 1, 6, 13, 19, 18, 17, 9, 2, 0, 5, 12, 11, 10, 3, 4] : Vertex → Vertex) i) = i from by decide +kernel

theorem perm12279_2_ok : Iso (graph .r12279) (graph .r12279) perm12279_2 := by unfold Iso; decide +kernel

def perm12279_2_indices : List ℕ := [28, 46, 49, 50, 48, 30, 27, 26, 8, 23, 47, 25, 43, 59, 45, 57, 52, 58, 56, 54, 31, 51, 33, 9, 29, 11, 7, 6, 0, 24, 5, 20, 44, 22, 41, 55, 42, 40, 53, 39, 37, 34, 36, 12, 32, 14, 1, 10, 4, 2, 3, 21, 16, 38, 19, 35, 18, 15, 17, 13]
theorem perm12279_2_stamps : relabelOK mesh12279 perm12279_2 perm12279_2_indices := by unfold relabelOK; decide +kernel


def perm12279_3 : Equiv.Perm Vertex where
  toFun := ![21, 18, 17, 16, 15, 20, 19, 11, 10, 9, 8, 7, 14, 13, 12, 4, 3, 2, 1, 6, 5, 0]
  invFun := ![21, 18, 17, 16, 15, 20, 19, 11, 10, 9, 8, 7, 14, 13, 12, 4, 3, 2, 1, 6, 5, 0]
  left_inv := show ∀ i : Vertex, (![21, 18, 17, 16, 15, 20, 19, 11, 10, 9, 8, 7, 14, 13, 12, 4, 3, 2, 1, 6, 5, 0] : Vertex → Vertex) ((![21, 18, 17, 16, 15, 20, 19, 11, 10, 9, 8, 7, 14, 13, 12, 4, 3, 2, 1, 6, 5, 0] : Vertex → Vertex) i) = i from by decide +kernel
  right_inv := show ∀ i : Vertex, (![21, 18, 17, 16, 15, 20, 19, 11, 10, 9, 8, 7, 14, 13, 12, 4, 3, 2, 1, 6, 5, 0] : Vertex → Vertex) ((![21, 18, 17, 16, 15, 20, 19, 11, 10, 9, 8, 7, 14, 13, 12, 4, 3, 2, 1, 6, 5, 0] : Vertex → Vertex) i) = i from by decide +kernel

theorem perm12279_3_ok : Iso (graph .r12279) (graph .r12279) perm12279_3 := by unfold Iso; decide +kernel

def perm12279_3_indices : List ℕ := [56, 54, 52, 50, 59, 58, 53, 55, 39, 37, 51, 36, 34, 48, 33, 31, 49, 30, 28, 46, 57, 47, 45, 40, 44, 42, 35, 38, 18, 32, 17, 15, 29, 14, 12, 26, 11, 9, 27, 8, 23, 43, 25, 41, 24, 22, 19, 21, 13, 16, 3, 10, 2, 6, 1, 7, 0, 20, 5, 4]
theorem perm12279_3_stamps : relabelOK mesh12279 perm12279_3 perm12279_3_indices := by unfold relabelOK; decide +kernel

def seed12279 : List (Seed .r12279) := [
  ⟨⟨0, by decide +kernel⟩,receipt4,verified4⟩,
  ⟨⟨1, by decide +kernel⟩,receipt5,verified5⟩,
  ⟨⟨2, by decide +kernel⟩,receipt6,verified6⟩,
  ⟨⟨3, by decide +kernel⟩,receipt7,verified7⟩,
  ⟨⟨4, by decide +kernel⟩,receipt28,verified28⟩,
  ⟨⟨5, by decide +kernel⟩,receipt29,verified29⟩,
  ⟨⟨6, by decide +kernel⟩,receipt30,verified30⟩,
  ⟨⟨7, by decide +kernel⟩,receipt31,verified31⟩,
  ⟨⟨8, by decide +kernel⟩,receipt51,verified51⟩,
  ⟨⟨12, by decide +kernel⟩,receipt52,verified52⟩,
  ⟨⟨16, by decide +kernel⟩,receipt53,verified53⟩,
  ⟨⟨20, by decide +kernel⟩,receipt67,verified67⟩,
  ⟨⟨24, by decide +kernel⟩,receipt72,verified72⟩,
  ⟨⟨28, by decide +kernel⟩,receipt73,verified73⟩,
  ⟨⟨32, by decide +kernel⟩,receipt74,verified74⟩,
  ⟨⟨36, by decide +kernel⟩,receipt75,verified75⟩,
  ⟨⟨40, by decide +kernel⟩,receipt76,verified76⟩,
  ⟨⟨44, by decide +kernel⟩,receipt77,verified77⟩,
  ⟨⟨48, by decide +kernel⟩,receipt79,verified79⟩,
  ⟨⟨50, by decide +kernel⟩,receipt80,verified80⟩,
  ⟨⟨52, by decide +kernel⟩,receipt81,verified81⟩,
  ⟨⟨54, by decide +kernel⟩,receipt82,verified82⟩,
  ⟨⟨58, by decide +kernel⟩,receipt85,verified85⟩,
  ⟨⟨62, by decide +kernel⟩,receipt86,verified86⟩,
  ⟨⟨63, by decide +kernel⟩,receipt94,verified94⟩,
  ⟨⟨65, by decide +kernel⟩,receipt95,verified95⟩,
  ⟨⟨67, by decide +kernel⟩,receipt96,verified96⟩]

theorem hit12279_9 : Normalizes seed12279 (rules12279[9]' (by decide +kernel)) :=
  take_image (s := seed12279) 8 9 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_10 : Normalizes seed12279 (rules12279[10]' (by decide +kernel)) :=
  take_image (s := seed12279) 8 10 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_11 : Normalizes seed12279 (rules12279[11]' (by decide +kernel)) :=
  take_image (s := seed12279) 8 11 (by decide +kernel) (by decide +kernel)
    perm12279_3 perm12279_3_ok (Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_13 : Normalizes seed12279 (rules12279[13]' (by decide +kernel)) :=
  take_image (s := seed12279) 9 13 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_14 : Normalizes seed12279 (rules12279[14]' (by decide +kernel)) :=
  take_image (s := seed12279) 9 14 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_15 : Normalizes seed12279 (rules12279[15]' (by decide +kernel)) :=
  take_image (s := seed12279) 9 15 (by decide +kernel) (by decide +kernel)
    perm12279_3 perm12279_3_ok (Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_17 : Normalizes seed12279 (rules12279[17]' (by decide +kernel)) :=
  take_image (s := seed12279) 10 17 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_18 : Normalizes seed12279 (rules12279[18]' (by decide +kernel)) :=
  take_image (s := seed12279) 10 18 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_19 : Normalizes seed12279 (rules12279[19]' (by decide +kernel)) :=
  take_image (s := seed12279) 10 19 (by decide +kernel) (by decide +kernel)
    perm12279_3 perm12279_3_ok (Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_21 : Normalizes seed12279 (rules12279[21]' (by decide +kernel)) :=
  take_image (s := seed12279) 11 21 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_22 : Normalizes seed12279 (rules12279[22]' (by decide +kernel)) :=
  take_image (s := seed12279) 11 22 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_23 : Normalizes seed12279 (rules12279[23]' (by decide +kernel)) :=
  take_image (s := seed12279) 11 23 (by decide +kernel) (by decide +kernel)
    perm12279_3 perm12279_3_ok (Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_25 : Normalizes seed12279 (rules12279[25]' (by decide +kernel)) :=
  take_image (s := seed12279) 12 25 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_26 : Normalizes seed12279 (rules12279[26]' (by decide +kernel)) :=
  take_image (s := seed12279) 12 26 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_27 : Normalizes seed12279 (rules12279[27]' (by decide +kernel)) :=
  take_image (s := seed12279) 12 27 (by decide +kernel) (by decide +kernel)
    perm12279_3 perm12279_3_ok (Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_29 : Normalizes seed12279 (rules12279[29]' (by decide +kernel)) :=
  take_image (s := seed12279) 13 29 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_30 : Normalizes seed12279 (rules12279[30]' (by decide +kernel)) :=
  take_image (s := seed12279) 13 30 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_31 : Normalizes seed12279 (rules12279[31]' (by decide +kernel)) :=
  take_image (s := seed12279) 13 31 (by decide +kernel) (by decide +kernel)
    perm12279_3 perm12279_3_ok (Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_33 : Normalizes seed12279 (rules12279[33]' (by decide +kernel)) :=
  take_image (s := seed12279) 14 33 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_34 : Normalizes seed12279 (rules12279[34]' (by decide +kernel)) :=
  take_image (s := seed12279) 14 34 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_35 : Normalizes seed12279 (rules12279[35]' (by decide +kernel)) :=
  take_image (s := seed12279) 14 35 (by decide +kernel) (by decide +kernel)
    perm12279_3 perm12279_3_ok (Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_37 : Normalizes seed12279 (rules12279[37]' (by decide +kernel)) :=
  take_image (s := seed12279) 15 37 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_38 : Normalizes seed12279 (rules12279[38]' (by decide +kernel)) :=
  take_image (s := seed12279) 15 38 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_39 : Normalizes seed12279 (rules12279[39]' (by decide +kernel)) :=
  take_image (s := seed12279) 15 39 (by decide +kernel) (by decide +kernel)
    perm12279_3 perm12279_3_ok (Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_41 : Normalizes seed12279 (rules12279[41]' (by decide +kernel)) :=
  take_image (s := seed12279) 16 41 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_42 : Normalizes seed12279 (rules12279[42]' (by decide +kernel)) :=
  take_image (s := seed12279) 16 42 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_43 : Normalizes seed12279 (rules12279[43]' (by decide +kernel)) :=
  take_image (s := seed12279) 16 43 (by decide +kernel) (by decide +kernel)
    perm12279_3 perm12279_3_ok (Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_45 : Normalizes seed12279 (rules12279[45]' (by decide +kernel)) :=
  take_image (s := seed12279) 17 45 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_46 : Normalizes seed12279 (rules12279[46]' (by decide +kernel)) :=
  take_image (s := seed12279) 17 46 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_47 : Normalizes seed12279 (rules12279[47]' (by decide +kernel)) :=
  take_image (s := seed12279) 17 47 (by decide +kernel) (by decide +kernel)
    perm12279_3 perm12279_3_ok (Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_49 : Normalizes seed12279 (rules12279[49]' (by decide +kernel)) :=
  take_image (s := seed12279) 18 49 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_51 : Normalizes seed12279 (rules12279[51]' (by decide +kernel)) :=
  take_image (s := seed12279) 19 51 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_53 : Normalizes seed12279 (rules12279[53]' (by decide +kernel)) :=
  take_image (s := seed12279) 20 53 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_55 : Normalizes seed12279 (rules12279[55]' (by decide +kernel)) :=
  take_image (s := seed12279) 21 55 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_56 : Normalizes seed12279 (rules12279[56]' (by decide +kernel)) :=
  take_image (s := seed12279) 21 56 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_57 : Normalizes seed12279 (rules12279[57]' (by decide +kernel)) :=
  take_image (s := seed12279) 21 57 (by decide +kernel) (by decide +kernel)
    perm12279_3 perm12279_3_ok (Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_59 : Normalizes seed12279 (rules12279[59]' (by decide +kernel)) :=
  take_image (s := seed12279) 22 59 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_60 : Normalizes seed12279 (rules12279[60]' (by decide +kernel)) :=
  take_image (s := seed12279) 22 60 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_61 : Normalizes seed12279 (rules12279[61]' (by decide +kernel)) :=
  take_image (s := seed12279) 22 61 (by decide +kernel) (by decide +kernel)
    perm12279_3 perm12279_3_ok (Indexed.correct perm12279_3_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_64 : Normalizes seed12279 (rules12279[64]' (by decide +kernel)) :=
  take_image (s := seed12279) 24 64 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_66 : Normalizes seed12279 (rules12279[66]' (by decide +kernel)) :=
  take_image (s := seed12279) 25 66 (by decide +kernel) (by decide +kernel)
    perm12279_2 perm12279_2_ok (Indexed.correct perm12279_2_stamps (by unfold Indexed; decide +kernel))

theorem hit12279_68 : Normalizes seed12279 (rules12279[68]' (by decide +kernel)) :=
  take_image (s := seed12279) 26 68 (by decide +kernel) (by decide +kernel)
    perm12279_1 perm12279_1_ok (Indexed.correct perm12279_1_stamps (by unfold Indexed; decide +kernel))

theorem reuse12279 : Covers seed12279 rules12279 :=
  Covers.cons (take_base (s := seed12279) 0 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed12279) 1 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed12279) 2 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed12279) 3 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed12279) 4 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed12279) 5 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed12279) 6 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed12279) 7 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed12279) 8 (by decide +kernel)) <|
  Covers.cons (hit12279_9) <|
  Covers.cons (hit12279_10) <|
  Covers.cons (hit12279_11) <|
  Covers.cons (take_base (s := seed12279) 9 (by decide +kernel)) <|
  Covers.cons (hit12279_13) <|
  Covers.cons (hit12279_14) <|
  Covers.cons (hit12279_15) <|
  Covers.cons (take_base (s := seed12279) 10 (by decide +kernel)) <|
  Covers.cons (hit12279_17) <|
  Covers.cons (hit12279_18) <|
  Covers.cons (hit12279_19) <|
  Covers.cons (take_base (s := seed12279) 11 (by decide +kernel)) <|
  Covers.cons (hit12279_21) <|
  Covers.cons (hit12279_22) <|
  Covers.cons (hit12279_23) <|
  Covers.cons (take_base (s := seed12279) 12 (by decide +kernel)) <|
  Covers.cons (hit12279_25) <|
  Covers.cons (hit12279_26) <|
  Covers.cons (hit12279_27) <|
  Covers.cons (take_base (s := seed12279) 13 (by decide +kernel)) <|
  Covers.cons (hit12279_29) <|
  Covers.cons (hit12279_30) <|
  Covers.cons (hit12279_31) <|
  Covers.cons (take_base (s := seed12279) 14 (by decide +kernel)) <|
  Covers.cons (hit12279_33) <|
  Covers.cons (hit12279_34) <|
  Covers.cons (hit12279_35) <|
  Covers.cons (take_base (s := seed12279) 15 (by decide +kernel)) <|
  Covers.cons (hit12279_37) <|
  Covers.cons (hit12279_38) <|
  Covers.cons (hit12279_39) <|
  Covers.cons (take_base (s := seed12279) 16 (by decide +kernel)) <|
  Covers.cons (hit12279_41) <|
  Covers.cons (hit12279_42) <|
  Covers.cons (hit12279_43) <|
  Covers.cons (take_base (s := seed12279) 17 (by decide +kernel)) <|
  Covers.cons (hit12279_45) <|
  Covers.cons (hit12279_46) <|
  Covers.cons (hit12279_47) <|
  Covers.cons (take_base (s := seed12279) 18 (by decide +kernel)) <|
  Covers.cons (hit12279_49) <|
  Covers.cons (take_base (s := seed12279) 19 (by decide +kernel)) <|
  Covers.cons (hit12279_51) <|
  Covers.cons (take_base (s := seed12279) 20 (by decide +kernel)) <|
  Covers.cons (hit12279_53) <|
  Covers.cons (take_base (s := seed12279) 21 (by decide +kernel)) <|
  Covers.cons (hit12279_55) <|
  Covers.cons (hit12279_56) <|
  Covers.cons (hit12279_57) <|
  Covers.cons (take_base (s := seed12279) 22 (by decide +kernel)) <|
  Covers.cons (hit12279_59) <|
  Covers.cons (hit12279_60) <|
  Covers.cons (hit12279_61) <|
  Covers.cons (take_base (s := seed12279) 23 (by decide +kernel)) <|
  Covers.cons (take_base (s := seed12279) 24 (by decide +kernel)) <|
  Covers.cons (hit12279_64) <|
  Covers.cons (take_base (s := seed12279) 25 (by decide +kernel)) <|
  Covers.cons (hit12279_66) <|
  Covers.cons (take_base (s := seed12279) 26 (by decide +kernel)) <|
  Covers.cons (hit12279_68) <|
  Covers.nil

def seed12280 : List (Seed .r12280) := [
  ⟨⟨0, by decide +kernel⟩,receipt1,verified1⟩]

theorem reuse12280 : Covers seed12280 rules12280 :=
  Covers.cons (take_base (s := seed12280) 0 (by decide +kernel)) <|
  Covers.nil

def originals : (r : Row) → List (Seed r)
  | .r262 => seed262
  | .r264 => seed264
  | .r454 => seed454
  | .r455 => seed455
  | .r5997 => seed5997
  | .r10154 => seed10154
  | .r12272 => seed12272
  | .r12279 => seed12279
  | .r12280 => seed12280

theorem reuse : ∀ r : Row, Covers (originals r) r.rules
  | .r262 => reuse262
  | .r264 => reuse264
  | .r454 => reuse454
  | .r455 => reuse455
  | .r5997 => reuse5997
  | .r10154 => reuse10154
  | .r12272 => reuse12272
  | .r12279 => reuse12279
  | .r12280 => reuse12280

end T22.Moment
