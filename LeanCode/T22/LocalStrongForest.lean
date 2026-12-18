import Mathlib.Tactic.IntervalCases
import T22.LocalStrongTree1
import T22.LocalStrongTree4
import T22.LocalStrongTree5
import T22.LocalStrongTree6
import T22.LocalStrongTree7
import T22.LocalStrongTree8
import T22.LocalStrongTree9
import T22.LocalStrongTree12
import T22.LocalStrongTree13
import T22.LocalStrongTree15
import T22.LocalStrongTree16
import T22.LocalStrongTree17
import T22.LocalStrongTree18
import T22.LocalStrongTree19
import T22.LocalStrongTree20
import T22.LocalStrongTree21
import T22.LocalStrongTree22
import T22.LocalStrongTree23
import T22.LocalStrongTree24
import T22.LocalStrongTree25
import T22.LocalStrongTree27
import T22.LocalStrongTree29
import T22.LocalStrongTree30
import T22.LocalStrongTree31
import T22.LocalStrongTree34
import T22.LocalStrongTree35
import T22.LocalStrongTree36
import T22.LocalStrongTree37
import T22.LocalStrongTree38
import T22.LocalStrongTree39
import T22.LocalStrongTree40
import T22.LocalStrongTree42
import T22.LocalStrongTree43
import T22.LocalStrongTree44
import T22.LocalStrongTree46
import T22.LocalStrongTree47
import T22.LocalStrongTree48
import T22.LocalStrongTree49
import T22.LocalStrongTree50
import T22.LocalStrongTree51
import T22.LocalStrongTree52
import T22.LocalStrongTree55
import T22.LocalStrongTree56
import T22.LocalStrongTree57
import T22.LocalStrongTree58
import T22.LocalStrongTree59
import T22.LocalStrongTree60
import T22.LocalStrongTree61

noncomputable section
namespace T22.Strong
def forest (i : Nat) : Option Tree :=
  match i with
  | 1 => some tree1
  | 4 => some tree4
  | 5 => some tree5
  | 6 => some tree6
  | 7 => some tree7
  | 8 => some tree8
  | 9 => some tree9
  | 12 => some tree12
  | 13 => some tree13
  | 15 => some tree15
  | 16 => some tree16
  | 17 => some tree17
  | 18 => some tree18
  | 19 => some tree19
  | 20 => some tree20
  | 21 => some tree21
  | 22 => some tree22
  | 23 => some tree23
  | 24 => some tree24
  | 25 => some tree25
  | 27 => some tree27
  | 29 => some tree29
  | 30 => some tree30
  | 31 => some tree31
  | 34 => some tree34
  | 35 => some tree35
  | 36 => some tree36
  | 37 => some tree37
  | 38 => some tree38
  | 39 => some tree39
  | 40 => some tree40
  | 42 => some tree42
  | 43 => some tree43
  | 44 => some tree44
  | 46 => some tree46
  | 47 => some tree47
  | 48 => some tree48
  | 49 => some tree49
  | 50 => some tree50
  | 51 => some tree51
  | 52 => some tree52
  | 55 => some tree55
  | 56 => some tree56
  | 57 => some tree57
  | 58 => some tree58
  | 59 => some tree59
  | 60 => some tree60
  | 61 => some tree61
  | _ => none

theorem forest_ok (i : Nat) (hi : i < 62) : (forest i).elim True (fun t => t.ok = true) := by
  interval_cases i
  · trivial
  · exact ok1
  · trivial
  · trivial
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · trivial
  · trivial
  · exact ok12
  · exact ok13
  · trivial
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · trivial
  · exact ok27
  · trivial
  · exact ok29
  · exact ok30
  · exact ok31
  · trivial
  · trivial
  · exact ok34
  · exact ok35
  · exact ok36
  · exact ok37
  · exact ok38
  · exact ok39
  · exact ok40
  · trivial
  · exact ok42
  · exact ok43
  · exact ok44
  · trivial
  · exact ok46
  · exact ok47
  · exact ok48
  · exact ok49
  · exact ok50
  · exact ok51
  · exact ok52
  · trivial
  · trivial
  · exact ok55
  · exact ok56
  · exact ok57
  · exact ok58
  · exact ok59
  · exact ok60
  · exact ok61

end T22.Strong
