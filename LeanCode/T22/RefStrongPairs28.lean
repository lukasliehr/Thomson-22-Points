import T22.RefStrongLoss
import T22.RefStrongData28

namespace T22.Labelled.Seal
set_option maxHeartbeats 15000000
set_option maxRecDepth 52000
set_option Elab.async false
private theorem p0_1 : ordinary28.pairPass 0 1 = true := by decide +kernel
private theorem p0_2 : ordinary28.pairPass 0 2 = true := by decide +kernel
private theorem p0_3 : ordinary28.pairPass 0 3 = true := by decide +kernel
private theorem p0_4 : ordinary28.pairPass 0 4 = true := by decide +kernel
private theorem p0_5 : ordinary28.pairPass 0 5 = true := by decide +kernel
private theorem p0_6 : ordinary28.pairPass 0 6 = true := by decide +kernel
private theorem p0_7 : ordinary28.pairPass 0 7 = true := by decide +kernel
private theorem p0_8 : ordinary28.pairPass 0 8 = true := by decide +kernel
private theorem p0_9 : ordinary28.pairPass 0 9 = true := by decide +kernel
private theorem p0_10 : ordinary28.pairPass 0 10 = true := by decide +kernel
private theorem p0_11 : ordinary28.pairPass 0 11 = true := by decide +kernel
private theorem p0_12 : ordinary28.pairPass 0 12 = true := by decide +kernel
private theorem p0_13 : ordinary28.pairPass 0 13 = true := by decide +kernel
private theorem p0_14 : ordinary28.pairPass 0 14 = true := by decide +kernel
private theorem p0_15 : ordinary28.pairPass 0 15 = true := by decide +kernel
private theorem p0_16 : ordinary28.pairPass 0 16 = true := by decide +kernel
private theorem p0_17 : ordinary28.pairPass 0 17 = true := by decide +kernel
private theorem p0_18 : ordinary28.pairPass 0 18 = true := by decide +kernel
private theorem p0_19 : ordinary28.pairPass 0 19 = true := by decide +kernel
private theorem p0_20 : ordinary28.pairPass 0 20 = true := by decide +kernel
private theorem p0_21 : ordinary28.pairPass 0 21 = true := by decide +kernel
private theorem p0 : ∀ j : Label, 0 < j → ordinary28.pairPass 0 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(0:Label)<0) h).elim
    · exact p0_1
    · exact p0_2
    · exact p0_3
    · exact p0_4
    · exact p0_5
    · exact p0_6
    · exact p0_7
    · exact p0_8
    · exact p0_9
    · exact p0_10
    · exact p0_11
    · exact p0_12
    · exact p0_13
    · exact p0_14
    · exact p0_15
    · exact p0_16
    · exact p0_17
    · exact p0_18
    · exact p0_19
    · exact p0_20
    · exact p0_21
private theorem p1_2 : ordinary28.pairPass 1 2 = true := by decide +kernel
private theorem p1_3 : ordinary28.pairPass 1 3 = true := by decide +kernel
private theorem p1_4 : ordinary28.pairPass 1 4 = true := by decide +kernel
private theorem p1_5 : ordinary28.pairPass 1 5 = true := by decide +kernel
private theorem p1_6 : ordinary28.pairPass 1 6 = true := by decide +kernel
private theorem p1_7 : ordinary28.pairPass 1 7 = true := by decide +kernel
private theorem p1_8 : ordinary28.pairPass 1 8 = true := by decide +kernel
private theorem p1_9 : ordinary28.pairPass 1 9 = true := by decide +kernel
private theorem p1_10 : ordinary28.pairPass 1 10 = true := by decide +kernel
private theorem p1_11 : ordinary28.pairPass 1 11 = true := by decide +kernel
private theorem p1_12 : ordinary28.pairPass 1 12 = true := by decide +kernel
private theorem p1_13 : ordinary28.pairPass 1 13 = true := by decide +kernel
private theorem p1_14 : ordinary28.pairPass 1 14 = true := by decide +kernel
private theorem p1_15 : ordinary28.pairPass 1 15 = true := by decide +kernel
private theorem p1_16 : ordinary28.pairPass 1 16 = true := by decide +kernel
private theorem p1_17 : ordinary28.pairPass 1 17 = true := by decide +kernel
private theorem p1_18 : ordinary28.pairPass 1 18 = true := by decide +kernel
private theorem p1_19 : ordinary28.pairPass 1 19 = true := by decide +kernel
private theorem p1_20 : ordinary28.pairPass 1 20 = true := by decide +kernel
private theorem p1_21 : ordinary28.pairPass 1 21 = true := by decide +kernel
private theorem p1 : ∀ j : Label, 1 < j → ordinary28.pairPass 1 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(1:Label)<0) h).elim
    · exact ((by decide : ¬(1:Label)<1) h).elim
    · exact p1_2
    · exact p1_3
    · exact p1_4
    · exact p1_5
    · exact p1_6
    · exact p1_7
    · exact p1_8
    · exact p1_9
    · exact p1_10
    · exact p1_11
    · exact p1_12
    · exact p1_13
    · exact p1_14
    · exact p1_15
    · exact p1_16
    · exact p1_17
    · exact p1_18
    · exact p1_19
    · exact p1_20
    · exact p1_21
private theorem p2_3 : ordinary28.pairPass 2 3 = true := by decide +kernel
private theorem p2_4 : ordinary28.pairPass 2 4 = true := by decide +kernel
private theorem p2_5 : ordinary28.pairPass 2 5 = true := by decide +kernel
private theorem p2_6 : ordinary28.pairPass 2 6 = true := by decide +kernel
private theorem p2_7 : ordinary28.pairPass 2 7 = true := by decide +kernel
private theorem p2_8 : ordinary28.pairPass 2 8 = true := by decide +kernel
private theorem p2_9 : ordinary28.pairPass 2 9 = true := by decide +kernel
private theorem p2_10 : ordinary28.pairPass 2 10 = true := by decide +kernel
private theorem p2_11 : ordinary28.pairPass 2 11 = true := by decide +kernel
private theorem p2_12 : ordinary28.pairPass 2 12 = true := by decide +kernel
private theorem p2_13 : ordinary28.pairPass 2 13 = true := by decide +kernel
private theorem p2_14 : ordinary28.pairPass 2 14 = true := by decide +kernel
private theorem p2_15 : ordinary28.pairPass 2 15 = true := by decide +kernel
private theorem p2_16 : ordinary28.pairPass 2 16 = true := by decide +kernel
private theorem p2_17 : ordinary28.pairPass 2 17 = true := by decide +kernel
private theorem p2_18 : ordinary28.pairPass 2 18 = true := by decide +kernel
private theorem p2_19 : ordinary28.pairPass 2 19 = true := by decide +kernel
private theorem p2_20 : ordinary28.pairPass 2 20 = true := by decide +kernel
private theorem p2_21 : ordinary28.pairPass 2 21 = true := by decide +kernel
private theorem p2 : ∀ j : Label, 2 < j → ordinary28.pairPass 2 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(2:Label)<0) h).elim
    · exact ((by decide : ¬(2:Label)<1) h).elim
    · exact ((by decide : ¬(2:Label)<2) h).elim
    · exact p2_3
    · exact p2_4
    · exact p2_5
    · exact p2_6
    · exact p2_7
    · exact p2_8
    · exact p2_9
    · exact p2_10
    · exact p2_11
    · exact p2_12
    · exact p2_13
    · exact p2_14
    · exact p2_15
    · exact p2_16
    · exact p2_17
    · exact p2_18
    · exact p2_19
    · exact p2_20
    · exact p2_21
private theorem p3_4 : ordinary28.pairPass 3 4 = true := by decide +kernel
private theorem p3_5 : ordinary28.pairPass 3 5 = true := by decide +kernel
private theorem p3_6 : ordinary28.pairPass 3 6 = true := by decide +kernel
private theorem p3_7 : ordinary28.pairPass 3 7 = true := by decide +kernel
private theorem p3_8 : ordinary28.pairPass 3 8 = true := by decide +kernel
private theorem p3_9 : ordinary28.pairPass 3 9 = true := by decide +kernel
private theorem p3_10 : ordinary28.pairPass 3 10 = true := by decide +kernel
private theorem p3_11 : ordinary28.pairPass 3 11 = true := by decide +kernel
private theorem p3_12 : ordinary28.pairPass 3 12 = true := by decide +kernel
private theorem p3_13 : ordinary28.pairPass 3 13 = true := by decide +kernel
private theorem p3_14 : ordinary28.pairPass 3 14 = true := by decide +kernel
private theorem p3_15 : ordinary28.pairPass 3 15 = true := by decide +kernel
private theorem p3_16 : ordinary28.pairPass 3 16 = true := by decide +kernel
private theorem p3_17 : ordinary28.pairPass 3 17 = true := by decide +kernel
private theorem p3_18 : ordinary28.pairPass 3 18 = true := by decide +kernel
private theorem p3_19 : ordinary28.pairPass 3 19 = true := by decide +kernel
private theorem p3_20 : ordinary28.pairPass 3 20 = true := by decide +kernel
private theorem p3_21 : ordinary28.pairPass 3 21 = true := by decide +kernel
private theorem p3 : ∀ j : Label, 3 < j → ordinary28.pairPass 3 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(3:Label)<0) h).elim
    · exact ((by decide : ¬(3:Label)<1) h).elim
    · exact ((by decide : ¬(3:Label)<2) h).elim
    · exact ((by decide : ¬(3:Label)<3) h).elim
    · exact p3_4
    · exact p3_5
    · exact p3_6
    · exact p3_7
    · exact p3_8
    · exact p3_9
    · exact p3_10
    · exact p3_11
    · exact p3_12
    · exact p3_13
    · exact p3_14
    · exact p3_15
    · exact p3_16
    · exact p3_17
    · exact p3_18
    · exact p3_19
    · exact p3_20
    · exact p3_21
private theorem p4_5 : ordinary28.pairPass 4 5 = true := by decide +kernel
private theorem p4_6 : ordinary28.pairPass 4 6 = true := by decide +kernel
private theorem p4_7 : ordinary28.pairPass 4 7 = true := by decide +kernel
private theorem p4_8 : ordinary28.pairPass 4 8 = true := by decide +kernel
private theorem p4_9 : ordinary28.pairPass 4 9 = true := by decide +kernel
private theorem p4_10 : ordinary28.pairPass 4 10 = true := by decide +kernel
private theorem p4_11 : ordinary28.pairPass 4 11 = true := by decide +kernel
private theorem p4_12 : ordinary28.pairPass 4 12 = true := by decide +kernel
private theorem p4_13 : ordinary28.pairPass 4 13 = true := by decide +kernel
private theorem p4_14 : ordinary28.pairPass 4 14 = true := by decide +kernel
private theorem p4_15 : ordinary28.pairPass 4 15 = true := by decide +kernel
private theorem p4_16 : ordinary28.pairPass 4 16 = true := by decide +kernel
private theorem p4_17 : ordinary28.pairPass 4 17 = true := by decide +kernel
private theorem p4_18 : ordinary28.pairPass 4 18 = true := by decide +kernel
private theorem p4_19 : ordinary28.pairPass 4 19 = true := by decide +kernel
private theorem p4_20 : ordinary28.pairPass 4 20 = true := by decide +kernel
private theorem p4_21 : ordinary28.pairPass 4 21 = true := by decide +kernel
private theorem p4 : ∀ j : Label, 4 < j → ordinary28.pairPass 4 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(4:Label)<0) h).elim
    · exact ((by decide : ¬(4:Label)<1) h).elim
    · exact ((by decide : ¬(4:Label)<2) h).elim
    · exact ((by decide : ¬(4:Label)<3) h).elim
    · exact ((by decide : ¬(4:Label)<4) h).elim
    · exact p4_5
    · exact p4_6
    · exact p4_7
    · exact p4_8
    · exact p4_9
    · exact p4_10
    · exact p4_11
    · exact p4_12
    · exact p4_13
    · exact p4_14
    · exact p4_15
    · exact p4_16
    · exact p4_17
    · exact p4_18
    · exact p4_19
    · exact p4_20
    · exact p4_21
private theorem p5_6 : ordinary28.pairPass 5 6 = true := by decide +kernel
private theorem p5_7 : ordinary28.pairPass 5 7 = true := by decide +kernel
private theorem p5_8 : ordinary28.pairPass 5 8 = true := by decide +kernel
private theorem p5_9 : ordinary28.pairPass 5 9 = true := by decide +kernel
private theorem p5_10 : ordinary28.pairPass 5 10 = true := by decide +kernel
private theorem p5_11 : ordinary28.pairPass 5 11 = true := by decide +kernel
private theorem p5_12 : ordinary28.pairPass 5 12 = true := by decide +kernel
private theorem p5_13 : ordinary28.pairPass 5 13 = true := by decide +kernel
private theorem p5_14 : ordinary28.pairPass 5 14 = true := by decide +kernel
private theorem p5_15 : ordinary28.pairPass 5 15 = true := by decide +kernel
private theorem p5_16 : ordinary28.pairPass 5 16 = true := by decide +kernel
private theorem p5_17 : ordinary28.pairPass 5 17 = true := by decide +kernel
private theorem p5_18 : ordinary28.pairPass 5 18 = true := by decide +kernel
private theorem p5_19 : ordinary28.pairPass 5 19 = true := by decide +kernel
private theorem p5_20 : ordinary28.pairPass 5 20 = true := by decide +kernel
private theorem p5_21 : ordinary28.pairPass 5 21 = true := by decide +kernel
private theorem p5 : ∀ j : Label, 5 < j → ordinary28.pairPass 5 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(5:Label)<0) h).elim
    · exact ((by decide : ¬(5:Label)<1) h).elim
    · exact ((by decide : ¬(5:Label)<2) h).elim
    · exact ((by decide : ¬(5:Label)<3) h).elim
    · exact ((by decide : ¬(5:Label)<4) h).elim
    · exact ((by decide : ¬(5:Label)<5) h).elim
    · exact p5_6
    · exact p5_7
    · exact p5_8
    · exact p5_9
    · exact p5_10
    · exact p5_11
    · exact p5_12
    · exact p5_13
    · exact p5_14
    · exact p5_15
    · exact p5_16
    · exact p5_17
    · exact p5_18
    · exact p5_19
    · exact p5_20
    · exact p5_21
private theorem p6_7 : ordinary28.pairPass 6 7 = true := by decide +kernel
private theorem p6_8 : ordinary28.pairPass 6 8 = true := by decide +kernel
private theorem p6_9 : ordinary28.pairPass 6 9 = true := by decide +kernel
private theorem p6_10 : ordinary28.pairPass 6 10 = true := by decide +kernel
private theorem p6_11 : ordinary28.pairPass 6 11 = true := by decide +kernel
private theorem p6_12 : ordinary28.pairPass 6 12 = true := by decide +kernel
private theorem p6_13 : ordinary28.pairPass 6 13 = true := by decide +kernel
private theorem p6_14 : ordinary28.pairPass 6 14 = true := by decide +kernel
private theorem p6_15 : ordinary28.pairPass 6 15 = true := by decide +kernel
private theorem p6_16 : ordinary28.pairPass 6 16 = true := by decide +kernel
private theorem p6_17 : ordinary28.pairPass 6 17 = true := by decide +kernel
private theorem p6_18 : ordinary28.pairPass 6 18 = true := by decide +kernel
private theorem p6_19 : ordinary28.pairPass 6 19 = true := by decide +kernel
private theorem p6_20 : ordinary28.pairPass 6 20 = true := by decide +kernel
private theorem p6_21 : ordinary28.pairPass 6 21 = true := by decide +kernel
private theorem p6 : ∀ j : Label, 6 < j → ordinary28.pairPass 6 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(6:Label)<0) h).elim
    · exact ((by decide : ¬(6:Label)<1) h).elim
    · exact ((by decide : ¬(6:Label)<2) h).elim
    · exact ((by decide : ¬(6:Label)<3) h).elim
    · exact ((by decide : ¬(6:Label)<4) h).elim
    · exact ((by decide : ¬(6:Label)<5) h).elim
    · exact ((by decide : ¬(6:Label)<6) h).elim
    · exact p6_7
    · exact p6_8
    · exact p6_9
    · exact p6_10
    · exact p6_11
    · exact p6_12
    · exact p6_13
    · exact p6_14
    · exact p6_15
    · exact p6_16
    · exact p6_17
    · exact p6_18
    · exact p6_19
    · exact p6_20
    · exact p6_21
private theorem p7_8 : ordinary28.pairPass 7 8 = true := by decide +kernel
private theorem p7_9 : ordinary28.pairPass 7 9 = true := by decide +kernel
private theorem p7_10 : ordinary28.pairPass 7 10 = true := by decide +kernel
private theorem p7_11 : ordinary28.pairPass 7 11 = true := by decide +kernel
private theorem p7_12 : ordinary28.pairPass 7 12 = true := by decide +kernel
private theorem p7_13 : ordinary28.pairPass 7 13 = true := by decide +kernel
private theorem p7_14 : ordinary28.pairPass 7 14 = true := by decide +kernel
private theorem p7_15 : ordinary28.pairPass 7 15 = true := by decide +kernel
private theorem p7_16 : ordinary28.pairPass 7 16 = true := by decide +kernel
private theorem p7_17 : ordinary28.pairPass 7 17 = true := by decide +kernel
private theorem p7_18 : ordinary28.pairPass 7 18 = true := by decide +kernel
private theorem p7_19 : ordinary28.pairPass 7 19 = true := by decide +kernel
private theorem p7_20 : ordinary28.pairPass 7 20 = true := by decide +kernel
private theorem p7_21 : ordinary28.pairPass 7 21 = true := by decide +kernel
private theorem p7 : ∀ j : Label, 7 < j → ordinary28.pairPass 7 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(7:Label)<0) h).elim
    · exact ((by decide : ¬(7:Label)<1) h).elim
    · exact ((by decide : ¬(7:Label)<2) h).elim
    · exact ((by decide : ¬(7:Label)<3) h).elim
    · exact ((by decide : ¬(7:Label)<4) h).elim
    · exact ((by decide : ¬(7:Label)<5) h).elim
    · exact ((by decide : ¬(7:Label)<6) h).elim
    · exact ((by decide : ¬(7:Label)<7) h).elim
    · exact p7_8
    · exact p7_9
    · exact p7_10
    · exact p7_11
    · exact p7_12
    · exact p7_13
    · exact p7_14
    · exact p7_15
    · exact p7_16
    · exact p7_17
    · exact p7_18
    · exact p7_19
    · exact p7_20
    · exact p7_21
private theorem p8_9 : ordinary28.pairPass 8 9 = true := by decide +kernel
private theorem p8_10 : ordinary28.pairPass 8 10 = true := by decide +kernel
private theorem p8_11 : ordinary28.pairPass 8 11 = true := by decide +kernel
private theorem p8_12 : ordinary28.pairPass 8 12 = true := by decide +kernel
private theorem p8_13 : ordinary28.pairPass 8 13 = true := by decide +kernel
private theorem p8_14 : ordinary28.pairPass 8 14 = true := by decide +kernel
private theorem p8_15 : ordinary28.pairPass 8 15 = true := by decide +kernel
private theorem p8_16 : ordinary28.pairPass 8 16 = true := by decide +kernel
private theorem p8_17 : ordinary28.pairPass 8 17 = true := by decide +kernel
private theorem p8_18 : ordinary28.pairPass 8 18 = true := by decide +kernel
private theorem p8_19 : ordinary28.pairPass 8 19 = true := by decide +kernel
private theorem p8_20 : ordinary28.pairPass 8 20 = true := by decide +kernel
private theorem p8_21 : ordinary28.pairPass 8 21 = true := by decide +kernel
private theorem p8 : ∀ j : Label, 8 < j → ordinary28.pairPass 8 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(8:Label)<0) h).elim
    · exact ((by decide : ¬(8:Label)<1) h).elim
    · exact ((by decide : ¬(8:Label)<2) h).elim
    · exact ((by decide : ¬(8:Label)<3) h).elim
    · exact ((by decide : ¬(8:Label)<4) h).elim
    · exact ((by decide : ¬(8:Label)<5) h).elim
    · exact ((by decide : ¬(8:Label)<6) h).elim
    · exact ((by decide : ¬(8:Label)<7) h).elim
    · exact ((by decide : ¬(8:Label)<8) h).elim
    · exact p8_9
    · exact p8_10
    · exact p8_11
    · exact p8_12
    · exact p8_13
    · exact p8_14
    · exact p8_15
    · exact p8_16
    · exact p8_17
    · exact p8_18
    · exact p8_19
    · exact p8_20
    · exact p8_21
private theorem p9_10 : ordinary28.pairPass 9 10 = true := by decide +kernel
private theorem p9_11 : ordinary28.pairPass 9 11 = true := by decide +kernel
private theorem p9_12 : ordinary28.pairPass 9 12 = true := by decide +kernel
private theorem p9_13 : ordinary28.pairPass 9 13 = true := by decide +kernel
private theorem p9_14 : ordinary28.pairPass 9 14 = true := by decide +kernel
private theorem p9_15 : ordinary28.pairPass 9 15 = true := by decide +kernel
private theorem p9_16 : ordinary28.pairPass 9 16 = true := by decide +kernel
private theorem p9_17 : ordinary28.pairPass 9 17 = true := by decide +kernel
private theorem p9_18 : ordinary28.pairPass 9 18 = true := by decide +kernel
private theorem p9_19 : ordinary28.pairPass 9 19 = true := by decide +kernel
private theorem p9_20 : ordinary28.pairPass 9 20 = true := by decide +kernel
private theorem p9_21 : ordinary28.pairPass 9 21 = true := by decide +kernel
private theorem p9 : ∀ j : Label, 9 < j → ordinary28.pairPass 9 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(9:Label)<0) h).elim
    · exact ((by decide : ¬(9:Label)<1) h).elim
    · exact ((by decide : ¬(9:Label)<2) h).elim
    · exact ((by decide : ¬(9:Label)<3) h).elim
    · exact ((by decide : ¬(9:Label)<4) h).elim
    · exact ((by decide : ¬(9:Label)<5) h).elim
    · exact ((by decide : ¬(9:Label)<6) h).elim
    · exact ((by decide : ¬(9:Label)<7) h).elim
    · exact ((by decide : ¬(9:Label)<8) h).elim
    · exact ((by decide : ¬(9:Label)<9) h).elim
    · exact p9_10
    · exact p9_11
    · exact p9_12
    · exact p9_13
    · exact p9_14
    · exact p9_15
    · exact p9_16
    · exact p9_17
    · exact p9_18
    · exact p9_19
    · exact p9_20
    · exact p9_21
private theorem p10_11 : ordinary28.pairPass 10 11 = true := by decide +kernel
private theorem p10_12 : ordinary28.pairPass 10 12 = true := by decide +kernel
private theorem p10_13 : ordinary28.pairPass 10 13 = true := by decide +kernel
private theorem p10_14 : ordinary28.pairPass 10 14 = true := by decide +kernel
private theorem p10_15 : ordinary28.pairPass 10 15 = true := by decide +kernel
private theorem p10_16 : ordinary28.pairPass 10 16 = true := by decide +kernel
private theorem p10_17 : ordinary28.pairPass 10 17 = true := by decide +kernel
private theorem p10_18 : ordinary28.pairPass 10 18 = true := by decide +kernel
private theorem p10_19 : ordinary28.pairPass 10 19 = true := by decide +kernel
private theorem p10_20 : ordinary28.pairPass 10 20 = true := by decide +kernel
private theorem p10_21 : ordinary28.pairPass 10 21 = true := by decide +kernel
private theorem p10 : ∀ j : Label, 10 < j → ordinary28.pairPass 10 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(10:Label)<0) h).elim
    · exact ((by decide : ¬(10:Label)<1) h).elim
    · exact ((by decide : ¬(10:Label)<2) h).elim
    · exact ((by decide : ¬(10:Label)<3) h).elim
    · exact ((by decide : ¬(10:Label)<4) h).elim
    · exact ((by decide : ¬(10:Label)<5) h).elim
    · exact ((by decide : ¬(10:Label)<6) h).elim
    · exact ((by decide : ¬(10:Label)<7) h).elim
    · exact ((by decide : ¬(10:Label)<8) h).elim
    · exact ((by decide : ¬(10:Label)<9) h).elim
    · exact ((by decide : ¬(10:Label)<10) h).elim
    · exact p10_11
    · exact p10_12
    · exact p10_13
    · exact p10_14
    · exact p10_15
    · exact p10_16
    · exact p10_17
    · exact p10_18
    · exact p10_19
    · exact p10_20
    · exact p10_21
private theorem p11_12 : ordinary28.pairPass 11 12 = true := by decide +kernel
private theorem p11_13 : ordinary28.pairPass 11 13 = true := by decide +kernel
private theorem p11_14 : ordinary28.pairPass 11 14 = true := by decide +kernel
private theorem p11_15 : ordinary28.pairPass 11 15 = true := by decide +kernel
private theorem p11_16 : ordinary28.pairPass 11 16 = true := by decide +kernel
private theorem p11_17 : ordinary28.pairPass 11 17 = true := by decide +kernel
private theorem p11_18 : ordinary28.pairPass 11 18 = true := by decide +kernel
private theorem p11_19 : ordinary28.pairPass 11 19 = true := by decide +kernel
private theorem p11_20 : ordinary28.pairPass 11 20 = true := by decide +kernel
private theorem p11_21 : ordinary28.pairPass 11 21 = true := by decide +kernel
private theorem p11 : ∀ j : Label, 11 < j → ordinary28.pairPass 11 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(11:Label)<0) h).elim
    · exact ((by decide : ¬(11:Label)<1) h).elim
    · exact ((by decide : ¬(11:Label)<2) h).elim
    · exact ((by decide : ¬(11:Label)<3) h).elim
    · exact ((by decide : ¬(11:Label)<4) h).elim
    · exact ((by decide : ¬(11:Label)<5) h).elim
    · exact ((by decide : ¬(11:Label)<6) h).elim
    · exact ((by decide : ¬(11:Label)<7) h).elim
    · exact ((by decide : ¬(11:Label)<8) h).elim
    · exact ((by decide : ¬(11:Label)<9) h).elim
    · exact ((by decide : ¬(11:Label)<10) h).elim
    · exact ((by decide : ¬(11:Label)<11) h).elim
    · exact p11_12
    · exact p11_13
    · exact p11_14
    · exact p11_15
    · exact p11_16
    · exact p11_17
    · exact p11_18
    · exact p11_19
    · exact p11_20
    · exact p11_21
private theorem p12_13 : ordinary28.pairPass 12 13 = true := by decide +kernel
private theorem p12_14 : ordinary28.pairPass 12 14 = true := by decide +kernel
private theorem p12_15 : ordinary28.pairPass 12 15 = true := by decide +kernel
private theorem p12_16 : ordinary28.pairPass 12 16 = true := by decide +kernel
private theorem p12_17 : ordinary28.pairPass 12 17 = true := by decide +kernel
private theorem p12_18 : ordinary28.pairPass 12 18 = true := by decide +kernel
private theorem p12_19 : ordinary28.pairPass 12 19 = true := by decide +kernel
private theorem p12_20 : ordinary28.pairPass 12 20 = true := by decide +kernel
private theorem p12_21 : ordinary28.pairPass 12 21 = true := by decide +kernel
private theorem p12 : ∀ j : Label, 12 < j → ordinary28.pairPass 12 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(12:Label)<0) h).elim
    · exact ((by decide : ¬(12:Label)<1) h).elim
    · exact ((by decide : ¬(12:Label)<2) h).elim
    · exact ((by decide : ¬(12:Label)<3) h).elim
    · exact ((by decide : ¬(12:Label)<4) h).elim
    · exact ((by decide : ¬(12:Label)<5) h).elim
    · exact ((by decide : ¬(12:Label)<6) h).elim
    · exact ((by decide : ¬(12:Label)<7) h).elim
    · exact ((by decide : ¬(12:Label)<8) h).elim
    · exact ((by decide : ¬(12:Label)<9) h).elim
    · exact ((by decide : ¬(12:Label)<10) h).elim
    · exact ((by decide : ¬(12:Label)<11) h).elim
    · exact ((by decide : ¬(12:Label)<12) h).elim
    · exact p12_13
    · exact p12_14
    · exact p12_15
    · exact p12_16
    · exact p12_17
    · exact p12_18
    · exact p12_19
    · exact p12_20
    · exact p12_21
private theorem p13_14 : ordinary28.pairPass 13 14 = true := by decide +kernel
private theorem p13_15 : ordinary28.pairPass 13 15 = true := by decide +kernel
private theorem p13_16 : ordinary28.pairPass 13 16 = true := by decide +kernel
private theorem p13_17 : ordinary28.pairPass 13 17 = true := by decide +kernel
private theorem p13_18 : ordinary28.pairPass 13 18 = true := by decide +kernel
private theorem p13_19 : ordinary28.pairPass 13 19 = true := by decide +kernel
private theorem p13_20 : ordinary28.pairPass 13 20 = true := by decide +kernel
private theorem p13_21 : ordinary28.pairPass 13 21 = true := by decide +kernel
private theorem p13 : ∀ j : Label, 13 < j → ordinary28.pairPass 13 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(13:Label)<0) h).elim
    · exact ((by decide : ¬(13:Label)<1) h).elim
    · exact ((by decide : ¬(13:Label)<2) h).elim
    · exact ((by decide : ¬(13:Label)<3) h).elim
    · exact ((by decide : ¬(13:Label)<4) h).elim
    · exact ((by decide : ¬(13:Label)<5) h).elim
    · exact ((by decide : ¬(13:Label)<6) h).elim
    · exact ((by decide : ¬(13:Label)<7) h).elim
    · exact ((by decide : ¬(13:Label)<8) h).elim
    · exact ((by decide : ¬(13:Label)<9) h).elim
    · exact ((by decide : ¬(13:Label)<10) h).elim
    · exact ((by decide : ¬(13:Label)<11) h).elim
    · exact ((by decide : ¬(13:Label)<12) h).elim
    · exact ((by decide : ¬(13:Label)<13) h).elim
    · exact p13_14
    · exact p13_15
    · exact p13_16
    · exact p13_17
    · exact p13_18
    · exact p13_19
    · exact p13_20
    · exact p13_21
private theorem p14_15 : ordinary28.pairPass 14 15 = true := by decide +kernel
private theorem p14_16 : ordinary28.pairPass 14 16 = true := by decide +kernel
private theorem p14_17 : ordinary28.pairPass 14 17 = true := by decide +kernel
private theorem p14_18 : ordinary28.pairPass 14 18 = true := by decide +kernel
private theorem p14_19 : ordinary28.pairPass 14 19 = true := by decide +kernel
private theorem p14_20 : ordinary28.pairPass 14 20 = true := by decide +kernel
private theorem p14_21 : ordinary28.pairPass 14 21 = true := by decide +kernel
private theorem p14 : ∀ j : Label, 14 < j → ordinary28.pairPass 14 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(14:Label)<0) h).elim
    · exact ((by decide : ¬(14:Label)<1) h).elim
    · exact ((by decide : ¬(14:Label)<2) h).elim
    · exact ((by decide : ¬(14:Label)<3) h).elim
    · exact ((by decide : ¬(14:Label)<4) h).elim
    · exact ((by decide : ¬(14:Label)<5) h).elim
    · exact ((by decide : ¬(14:Label)<6) h).elim
    · exact ((by decide : ¬(14:Label)<7) h).elim
    · exact ((by decide : ¬(14:Label)<8) h).elim
    · exact ((by decide : ¬(14:Label)<9) h).elim
    · exact ((by decide : ¬(14:Label)<10) h).elim
    · exact ((by decide : ¬(14:Label)<11) h).elim
    · exact ((by decide : ¬(14:Label)<12) h).elim
    · exact ((by decide : ¬(14:Label)<13) h).elim
    · exact ((by decide : ¬(14:Label)<14) h).elim
    · exact p14_15
    · exact p14_16
    · exact p14_17
    · exact p14_18
    · exact p14_19
    · exact p14_20
    · exact p14_21
private theorem p15_16 : ordinary28.pairPass 15 16 = true := by decide +kernel
private theorem p15_17 : ordinary28.pairPass 15 17 = true := by decide +kernel
private theorem p15_18 : ordinary28.pairPass 15 18 = true := by decide +kernel
private theorem p15_19 : ordinary28.pairPass 15 19 = true := by decide +kernel
private theorem p15_20 : ordinary28.pairPass 15 20 = true := by decide +kernel
private theorem p15_21 : ordinary28.pairPass 15 21 = true := by decide +kernel
private theorem p15 : ∀ j : Label, 15 < j → ordinary28.pairPass 15 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(15:Label)<0) h).elim
    · exact ((by decide : ¬(15:Label)<1) h).elim
    · exact ((by decide : ¬(15:Label)<2) h).elim
    · exact ((by decide : ¬(15:Label)<3) h).elim
    · exact ((by decide : ¬(15:Label)<4) h).elim
    · exact ((by decide : ¬(15:Label)<5) h).elim
    · exact ((by decide : ¬(15:Label)<6) h).elim
    · exact ((by decide : ¬(15:Label)<7) h).elim
    · exact ((by decide : ¬(15:Label)<8) h).elim
    · exact ((by decide : ¬(15:Label)<9) h).elim
    · exact ((by decide : ¬(15:Label)<10) h).elim
    · exact ((by decide : ¬(15:Label)<11) h).elim
    · exact ((by decide : ¬(15:Label)<12) h).elim
    · exact ((by decide : ¬(15:Label)<13) h).elim
    · exact ((by decide : ¬(15:Label)<14) h).elim
    · exact ((by decide : ¬(15:Label)<15) h).elim
    · exact p15_16
    · exact p15_17
    · exact p15_18
    · exact p15_19
    · exact p15_20
    · exact p15_21
private theorem p16_17 : ordinary28.pairPass 16 17 = true := by decide +kernel
private theorem p16_18 : ordinary28.pairPass 16 18 = true := by decide +kernel
private theorem p16_19 : ordinary28.pairPass 16 19 = true := by decide +kernel
private theorem p16_20 : ordinary28.pairPass 16 20 = true := by decide +kernel
private theorem p16_21 : ordinary28.pairPass 16 21 = true := by decide +kernel
private theorem p16 : ∀ j : Label, 16 < j → ordinary28.pairPass 16 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(16:Label)<0) h).elim
    · exact ((by decide : ¬(16:Label)<1) h).elim
    · exact ((by decide : ¬(16:Label)<2) h).elim
    · exact ((by decide : ¬(16:Label)<3) h).elim
    · exact ((by decide : ¬(16:Label)<4) h).elim
    · exact ((by decide : ¬(16:Label)<5) h).elim
    · exact ((by decide : ¬(16:Label)<6) h).elim
    · exact ((by decide : ¬(16:Label)<7) h).elim
    · exact ((by decide : ¬(16:Label)<8) h).elim
    · exact ((by decide : ¬(16:Label)<9) h).elim
    · exact ((by decide : ¬(16:Label)<10) h).elim
    · exact ((by decide : ¬(16:Label)<11) h).elim
    · exact ((by decide : ¬(16:Label)<12) h).elim
    · exact ((by decide : ¬(16:Label)<13) h).elim
    · exact ((by decide : ¬(16:Label)<14) h).elim
    · exact ((by decide : ¬(16:Label)<15) h).elim
    · exact ((by decide : ¬(16:Label)<16) h).elim
    · exact p16_17
    · exact p16_18
    · exact p16_19
    · exact p16_20
    · exact p16_21
private theorem p17_18 : ordinary28.pairPass 17 18 = true := by decide +kernel
private theorem p17_19 : ordinary28.pairPass 17 19 = true := by decide +kernel
private theorem p17_20 : ordinary28.pairPass 17 20 = true := by decide +kernel
private theorem p17_21 : ordinary28.pairPass 17 21 = true := by decide +kernel
private theorem p17 : ∀ j : Label, 17 < j → ordinary28.pairPass 17 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(17:Label)<0) h).elim
    · exact ((by decide : ¬(17:Label)<1) h).elim
    · exact ((by decide : ¬(17:Label)<2) h).elim
    · exact ((by decide : ¬(17:Label)<3) h).elim
    · exact ((by decide : ¬(17:Label)<4) h).elim
    · exact ((by decide : ¬(17:Label)<5) h).elim
    · exact ((by decide : ¬(17:Label)<6) h).elim
    · exact ((by decide : ¬(17:Label)<7) h).elim
    · exact ((by decide : ¬(17:Label)<8) h).elim
    · exact ((by decide : ¬(17:Label)<9) h).elim
    · exact ((by decide : ¬(17:Label)<10) h).elim
    · exact ((by decide : ¬(17:Label)<11) h).elim
    · exact ((by decide : ¬(17:Label)<12) h).elim
    · exact ((by decide : ¬(17:Label)<13) h).elim
    · exact ((by decide : ¬(17:Label)<14) h).elim
    · exact ((by decide : ¬(17:Label)<15) h).elim
    · exact ((by decide : ¬(17:Label)<16) h).elim
    · exact ((by decide : ¬(17:Label)<17) h).elim
    · exact p17_18
    · exact p17_19
    · exact p17_20
    · exact p17_21
private theorem p18_19 : ordinary28.pairPass 18 19 = true := by decide +kernel
private theorem p18_20 : ordinary28.pairPass 18 20 = true := by decide +kernel
private theorem p18_21 : ordinary28.pairPass 18 21 = true := by decide +kernel
private theorem p18 : ∀ j : Label, 18 < j → ordinary28.pairPass 18 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(18:Label)<0) h).elim
    · exact ((by decide : ¬(18:Label)<1) h).elim
    · exact ((by decide : ¬(18:Label)<2) h).elim
    · exact ((by decide : ¬(18:Label)<3) h).elim
    · exact ((by decide : ¬(18:Label)<4) h).elim
    · exact ((by decide : ¬(18:Label)<5) h).elim
    · exact ((by decide : ¬(18:Label)<6) h).elim
    · exact ((by decide : ¬(18:Label)<7) h).elim
    · exact ((by decide : ¬(18:Label)<8) h).elim
    · exact ((by decide : ¬(18:Label)<9) h).elim
    · exact ((by decide : ¬(18:Label)<10) h).elim
    · exact ((by decide : ¬(18:Label)<11) h).elim
    · exact ((by decide : ¬(18:Label)<12) h).elim
    · exact ((by decide : ¬(18:Label)<13) h).elim
    · exact ((by decide : ¬(18:Label)<14) h).elim
    · exact ((by decide : ¬(18:Label)<15) h).elim
    · exact ((by decide : ¬(18:Label)<16) h).elim
    · exact ((by decide : ¬(18:Label)<17) h).elim
    · exact ((by decide : ¬(18:Label)<18) h).elim
    · exact p18_19
    · exact p18_20
    · exact p18_21
private theorem p19_20 : ordinary28.pairPass 19 20 = true := by decide +kernel
private theorem p19_21 : ordinary28.pairPass 19 21 = true := by decide +kernel
private theorem p19 : ∀ j : Label, 19 < j → ordinary28.pairPass 19 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(19:Label)<0) h).elim
    · exact ((by decide : ¬(19:Label)<1) h).elim
    · exact ((by decide : ¬(19:Label)<2) h).elim
    · exact ((by decide : ¬(19:Label)<3) h).elim
    · exact ((by decide : ¬(19:Label)<4) h).elim
    · exact ((by decide : ¬(19:Label)<5) h).elim
    · exact ((by decide : ¬(19:Label)<6) h).elim
    · exact ((by decide : ¬(19:Label)<7) h).elim
    · exact ((by decide : ¬(19:Label)<8) h).elim
    · exact ((by decide : ¬(19:Label)<9) h).elim
    · exact ((by decide : ¬(19:Label)<10) h).elim
    · exact ((by decide : ¬(19:Label)<11) h).elim
    · exact ((by decide : ¬(19:Label)<12) h).elim
    · exact ((by decide : ¬(19:Label)<13) h).elim
    · exact ((by decide : ¬(19:Label)<14) h).elim
    · exact ((by decide : ¬(19:Label)<15) h).elim
    · exact ((by decide : ¬(19:Label)<16) h).elim
    · exact ((by decide : ¬(19:Label)<17) h).elim
    · exact ((by decide : ¬(19:Label)<18) h).elim
    · exact ((by decide : ¬(19:Label)<19) h).elim
    · exact p19_20
    · exact p19_21
private theorem p20_21 : ordinary28.pairPass 20 21 = true := by decide +kernel
private theorem p20 : ∀ j : Label, 20 < j → ordinary28.pairPass 20 j = true :=
  fun j h => by
    fin_cases j
    · exact ((by decide : ¬(20:Label)<0) h).elim
    · exact ((by decide : ¬(20:Label)<1) h).elim
    · exact ((by decide : ¬(20:Label)<2) h).elim
    · exact ((by decide : ¬(20:Label)<3) h).elim
    · exact ((by decide : ¬(20:Label)<4) h).elim
    · exact ((by decide : ¬(20:Label)<5) h).elim
    · exact ((by decide : ¬(20:Label)<6) h).elim
    · exact ((by decide : ¬(20:Label)<7) h).elim
    · exact ((by decide : ¬(20:Label)<8) h).elim
    · exact ((by decide : ¬(20:Label)<9) h).elim
    · exact ((by decide : ¬(20:Label)<10) h).elim
    · exact ((by decide : ¬(20:Label)<11) h).elim
    · exact ((by decide : ¬(20:Label)<12) h).elim
    · exact ((by decide : ¬(20:Label)<13) h).elim
    · exact ((by decide : ¬(20:Label)<14) h).elim
    · exact ((by decide : ¬(20:Label)<15) h).elim
    · exact ((by decide : ¬(20:Label)<16) h).elim
    · exact ((by decide : ¬(20:Label)<17) h).elim
    · exact ((by decide : ¬(20:Label)<18) h).elim
    · exact ((by decide : ¬(20:Label)<19) h).elim
    · exact ((by decide : ¬(20:Label)<20) h).elim
    · exact p20_21
theorem ordinary28_pairs : ∀ i j, i < j → ordinary28.pairPass i j = true :=
  fun i j h => by
    fin_cases i
    · exact p0 j h
    · exact p1 j h
    · exact p2 j h
    · exact p3 j h
    · exact p4 j h
    · exact p5 j h
    · exact p6 j h
    · exact p7 j h
    · exact p8 j h
    · exact p9 j h
    · exact p10 j h
    · exact p11 j h
    · exact p12 j h
    · exact p13 j h
    · exact p14 j h
    · exact p15 j h
    · exact p16 j h
    · exact p17 j h
    · exact p18 j h
    · exact p19 j h
    · exact p20 j h
    · exact (not_lt_of_ge (Fin.le_last _) h).elim

end T22.Labelled.Seal
