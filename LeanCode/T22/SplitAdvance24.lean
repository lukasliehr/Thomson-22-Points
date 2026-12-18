import T22.Split17Tight
import T22.SplitNext17_0000
import T22.SplitNext17_0001
import T22.SplitNext17_0002
import T22.SplitNext17_0003
import T22.SplitNext17_0004
import T22.SplitNext17_0005
import T22.SplitNext17_0006
import T22.SplitNext17_0007
import T22.SplitNext17_0008
import T22.SplitNext17_0009
import T22.SplitNext17_0010
import T22.SplitNext17_0011
import T22.SplitNext17_0012
import T22.SplitNext17_0013
import T22.SplitNext17_0014
import T22.SplitNext17_0015
import T22.SplitNext17_0016
import T22.SplitNext17_0017
import T22.SplitNext17_0018
import T22.SplitNext17_0019
import T22.SplitNext17_0020
import T22.SplitNext17_0021
import T22.SplitNext17_0022
import T22.SplitNext17_0023

/-! Kernel-checked leading segment. The target prefix ends at the last
row made available in this segment. Indices are zero based, with exclusive
upper bounds. -/
noncomputable section
namespace T22.Split
open Drawing Layers

theorem through24 : Gate.Slice flat17 (takeRows flat18 26542) 17 0 28556 :=
  (Gate.Slice.link (Gate.Slice.link (Gate.Slice.link (Gate.Slice.link piece17_0 (Gate.Slice.link piece17_1 piece17_2 (by decide)) (by decide)) (Gate.Slice.link piece17_3 (Gate.Slice.link piece17_4 piece17_5 (by decide)) (by decide)) (by decide)) (Gate.Slice.link (Gate.Slice.link piece17_6 (Gate.Slice.link piece17_7 piece17_8 (by decide)) (by decide)) (Gate.Slice.link piece17_9 (Gate.Slice.link piece17_10 piece17_11 (by decide)) (by decide)) (by decide)) (by decide)) (Gate.Slice.link (Gate.Slice.link (Gate.Slice.link piece17_12 (Gate.Slice.link piece17_13 piece17_14 (by decide)) (by decide)) (Gate.Slice.link piece17_15 (Gate.Slice.link piece17_16 piece17_17 (by decide)) (by decide)) (by decide)) (Gate.Slice.link (Gate.Slice.link piece17_18 (Gate.Slice.link piece17_19 piece17_20 (by decide)) (by decide)) (Gate.Slice.link piece17_21 (Gate.Slice.link piece17_22 piece17_23 (by decide)) (by decide)) (by decide)) (by decide)) (by decide))

def Residual24 := Remainder flat17 flat18 17 28556 26542
def Residual8_24 := Remainder8 flat17 flat18 17 28556 26542

theorem coverage24 (hc : Residual24) : LaterFour :=
  Gate.Slice.partial_ok through24 (by decide) hc

theorem coverage8_24 (hc : Residual8_24) : Later :=
  Gate.Slice.partial8 through24 (by decide) hc

end T22.Split
#print axioms T22.Split.coverage24
#print axioms T22.Split.coverage8_24
