import T22.MomentMarkClosure

/-! A stable index for incremental replay and for the final assembly.
The full bundle is only a conjunction of the 110 individual results. -/
namespace T22.Moment.Marked
open T22.Moment.Interval

def SolvedAt : ℕ → Prop
  | 0 => Solved task0
  | 1 => Solved task1
  | 2 => Solved task2
  | 3 => Solved task3
  | 4 => Solved task4
  | 5 => Solved task5
  | 6 => Solved task6
  | 7 => Solved task7
  | 8 => Solved task8
  | 9 => Solved task9
  | 10 => Solved task10
  | 11 => Solved task11
  | 12 => Solved task12
  | 13 => Solved task13
  | 14 => Solved task14
  | 15 => Solved task15
  | 16 => Solved task16
  | 17 => Solved task17
  | 18 => Solved task18
  | 19 => Solved task19
  | 20 => Solved task20
  | 21 => Solved task21
  | 22 => Solved task22
  | 23 => Solved task23
  | 24 => Solved task24
  | 25 => Solved task25
  | 26 => Solved task26
  | 27 => Solved task27
  | 28 => Solved task28
  | 29 => Solved task29
  | 30 => Solved task30
  | 31 => Solved task31
  | 32 => Solved task32
  | 33 => Solved task33
  | 34 => Solved task34
  | 35 => Solved task35
  | 36 => Solved task36
  | 37 => Solved task37
  | 38 => Solved task38
  | 39 => Solved task39
  | 40 => Solved task40
  | 41 => Solved task41
  | 42 => Solved task42
  | 43 => Solved task43
  | 44 => Solved task44
  | 45 => Solved task45
  | 46 => Solved task46
  | 47 => Solved task47
  | 48 => Solved task48
  | 49 => Solved task49
  | 50 => Solved task50
  | 51 => Solved task51
  | 52 => Solved task52
  | 53 => Solved task53
  | 54 => Solved task54
  | 55 => Solved task55
  | 56 => Solved task56
  | 57 => Solved task57
  | 58 => Solved task58
  | 59 => Solved task59
  | 60 => Solved task60
  | 61 => Solved task61
  | 62 => Solved task62
  | 63 => Solved task63
  | 64 => Solved task64
  | 65 => Solved task65
  | 66 => Solved task66
  | 67 => Solved task67
  | 68 => Solved task68
  | 69 => Solved task69
  | 70 => Solved task70
  | 71 => Solved task71
  | 72 => Solved task72
  | 73 => Solved task73
  | 74 => Solved task74
  | 75 => Solved task75
  | 76 => Solved task76
  | 77 => Solved task77
  | 78 => Solved task78
  | 79 => Solved task79
  | 80 => Solved task80
  | 81 => Solved task81
  | 82 => Solved task82
  | 83 => Solved task83
  | 84 => Solved task84
  | 85 => Solved task85
  | 86 => Solved task86
  | 87 => Solved task87
  | 88 => Solved task88
  | 89 => Solved task89
  | 90 => Solved task90
  | 91 => Solved task91
  | 92 => Solved task92
  | 93 => Solved task93
  | 94 => Solved task94
  | 95 => Solved task95
  | 96 => Solved task96
  | 97 => Solved task97
  | 98 => Solved task98
  | 99 => Solved task99
  | 100 => Solved task100
  | 101 => Solved task101
  | 102 => Solved task102
  | 103 => Solved task103
  | 104 => Solved task104
  | 105 => Solved task105
  | 106 => Solved task106
  | 107 => Solved task107
  | 108 => Solved task108
  | 109 => Solved task109
  | _ => True

def Remaining (checked : List ℕ) : Prop :=
  ∀ i < 110, i ∉ checked → SolvedAt i

structure Bundle : Prop where
  proof0 : Solved task0
  proof1 : Solved task1
  proof2 : Solved task2
  proof3 : Solved task3
  proof4 : Solved task4
  proof5 : Solved task5
  proof6 : Solved task6
  proof7 : Solved task7
  proof8 : Solved task8
  proof9 : Solved task9
  proof10 : Solved task10
  proof11 : Solved task11
  proof12 : Solved task12
  proof13 : Solved task13
  proof14 : Solved task14
  proof15 : Solved task15
  proof16 : Solved task16
  proof17 : Solved task17
  proof18 : Solved task18
  proof19 : Solved task19
  proof20 : Solved task20
  proof21 : Solved task21
  proof22 : Solved task22
  proof23 : Solved task23
  proof24 : Solved task24
  proof25 : Solved task25
  proof26 : Solved task26
  proof27 : Solved task27
  proof28 : Solved task28
  proof29 : Solved task29
  proof30 : Solved task30
  proof31 : Solved task31
  proof32 : Solved task32
  proof33 : Solved task33
  proof34 : Solved task34
  proof35 : Solved task35
  proof36 : Solved task36
  proof37 : Solved task37
  proof38 : Solved task38
  proof39 : Solved task39
  proof40 : Solved task40
  proof41 : Solved task41
  proof42 : Solved task42
  proof43 : Solved task43
  proof44 : Solved task44
  proof45 : Solved task45
  proof46 : Solved task46
  proof47 : Solved task47
  proof48 : Solved task48
  proof49 : Solved task49
  proof50 : Solved task50
  proof51 : Solved task51
  proof52 : Solved task52
  proof53 : Solved task53
  proof54 : Solved task54
  proof55 : Solved task55
  proof56 : Solved task56
  proof57 : Solved task57
  proof58 : Solved task58
  proof59 : Solved task59
  proof60 : Solved task60
  proof61 : Solved task61
  proof62 : Solved task62
  proof63 : Solved task63
  proof64 : Solved task64
  proof65 : Solved task65
  proof66 : Solved task66
  proof67 : Solved task67
  proof68 : Solved task68
  proof69 : Solved task69
  proof70 : Solved task70
  proof71 : Solved task71
  proof72 : Solved task72
  proof73 : Solved task73
  proof74 : Solved task74
  proof75 : Solved task75
  proof76 : Solved task76
  proof77 : Solved task77
  proof78 : Solved task78
  proof79 : Solved task79
  proof80 : Solved task80
  proof81 : Solved task81
  proof82 : Solved task82
  proof83 : Solved task83
  proof84 : Solved task84
  proof85 : Solved task85
  proof86 : Solved task86
  proof87 : Solved task87
  proof88 : Solved task88
  proof89 : Solved task89
  proof90 : Solved task90
  proof91 : Solved task91
  proof92 : Solved task92
  proof93 : Solved task93
  proof94 : Solved task94
  proof95 : Solved task95
  proof96 : Solved task96
  proof97 : Solved task97
  proof98 : Solved task98
  proof99 : Solved task99
  proof100 : Solved task100
  proof101 : Solved task101
  proof102 : Solved task102
  proof103 : Solved task103
  proof104 : Solved task104
  proof105 : Solved task105
  proof106 : Solved task106
  proof107 : Solved task107
  proof108 : Solved task108
  proof109 : Solved task109

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem Bundle.allSolved (b : Bundle) : AllSolved := by
  intro r
  cases r with
  | r262 =>
    simp only [plans,List.forall_mem_cons]
    exact ⟨b.proof8, b.proof9, b.proof10, b.proof11, b.proof12, b.proof13, b.proof14, b.proof32, b.proof33, b.proof34, b.proof56, b.proof58, b.proof83, b.proof84, b.proof88, b.proof89, b.proof90, b.proof101, b.proof102, b.proof105, b.proof106, b.proof107, b.proof108, by simp⟩
  | r264 =>
    simp only [plans,List.forall_mem_cons]
    exact ⟨b.proof15, b.proof16, b.proof17, b.proof18, b.proof19, b.proof20, b.proof21, b.proof22, b.proof26, b.proof27, b.proof35, b.proof36, b.proof37, b.proof38, b.proof41, b.proof42, b.proof43, b.proof44, b.proof45, b.proof46, b.proof47, b.proof48, b.proof54, b.proof55, b.proof57, b.proof59, b.proof60, b.proof61, b.proof62, b.proof63, b.proof64, b.proof65, b.proof66, b.proof68, b.proof69, b.proof70, b.proof71, b.proof78, b.proof87, b.proof91, b.proof92, b.proof93, b.proof97, b.proof98, b.proof99, b.proof100, b.proof103, b.proof104, b.proof109, by simp⟩
  | r454 =>
    simp only [plans,List.forall_mem_cons]
    exact ⟨b.proof3, by simp⟩
  | r455 =>
    simp only [plans,List.forall_mem_cons]
    exact ⟨b.proof0, b.proof23, b.proof24, b.proof25, b.proof39, b.proof40, by simp⟩
  | r5997 =>
    simp only [plans,List.forall_mem_cons]
    exact ⟨b.proof50, by simp⟩
  | r10154 =>
    simp only [plans,List.forall_mem_cons]
    exact ⟨b.proof49, by simp⟩
  | r12272 =>
    simp only [plans,List.forall_mem_cons]
    exact ⟨b.proof2, by simp⟩
  | r12279 =>
    simp only [plans,List.forall_mem_cons]
    exact ⟨b.proof4, b.proof5, b.proof6, b.proof7, b.proof28, b.proof29, b.proof30, b.proof31, b.proof51, b.proof52, b.proof53, b.proof67, b.proof72, b.proof73, b.proof74, b.proof75, b.proof76, b.proof77, b.proof79, b.proof80, b.proof81, b.proof82, b.proof85, b.proof86, b.proof94, b.proof95, b.proof96, by simp⟩
  | r12280 =>
    simp only [plans,List.forall_mem_cons]
    exact ⟨b.proof1, by simp⟩

end T22.Moment.Marked
