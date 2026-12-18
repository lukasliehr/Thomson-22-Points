import T22.MomentMarkDispatch

/-! Incremental accounting, following the decoded-bank method of
N16.Typed.Bank. A step consumes a result with its indexed mathematical
type. Membership gives that exact result without rechecking the
underlying graph or carrying a new assumption about its proof. -/
namespace T22.Moment.Marked

inductive Paid : List ℕ → Prop
  | nil : Paid []
  | step {i : ℕ} {l : List ℕ} (hs : SolvedAt i) (hp : Paid l) : Paid (i::l)

theorem Paid.get {l : List ℕ} (h : Paid l) {i : ℕ} (hi : i ∈ l) : SolvedAt i := by
  induction h with
  | nil => simp at hi
  | step hs _ ih =>
    rcases List.mem_cons.mp hi with rfl|ha
    · exact hs
    · exact ih ha

theorem Paid.append {l m : List ℕ} (h : Paid l) (g : Paid m) : Paid (l++m) := by
  induction h with
  | nil => exact g
  | step hs _ ih => exact .step hs ih

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem Paid.complete {l : List ℕ} (h : Paid l) (r : Remaining l) : AllSolved :=
  have solve (i : ℕ) (hi : i < 110) : SolvedAt i :=
    if he : i ∈ l then h.get he else r i hi he
  Bundle.allSolved {
    proof0 := solve 0 (by decide)
    proof1 := solve 1 (by decide)
    proof2 := solve 2 (by decide)
    proof3 := solve 3 (by decide)
    proof4 := solve 4 (by decide)
    proof5 := solve 5 (by decide)
    proof6 := solve 6 (by decide)
    proof7 := solve 7 (by decide)
    proof8 := solve 8 (by decide)
    proof9 := solve 9 (by decide)
    proof10 := solve 10 (by decide)
    proof11 := solve 11 (by decide)
    proof12 := solve 12 (by decide)
    proof13 := solve 13 (by decide)
    proof14 := solve 14 (by decide)
    proof15 := solve 15 (by decide)
    proof16 := solve 16 (by decide)
    proof17 := solve 17 (by decide)
    proof18 := solve 18 (by decide)
    proof19 := solve 19 (by decide)
    proof20 := solve 20 (by decide)
    proof21 := solve 21 (by decide)
    proof22 := solve 22 (by decide)
    proof23 := solve 23 (by decide)
    proof24 := solve 24 (by decide)
    proof25 := solve 25 (by decide)
    proof26 := solve 26 (by decide)
    proof27 := solve 27 (by decide)
    proof28 := solve 28 (by decide)
    proof29 := solve 29 (by decide)
    proof30 := solve 30 (by decide)
    proof31 := solve 31 (by decide)
    proof32 := solve 32 (by decide)
    proof33 := solve 33 (by decide)
    proof34 := solve 34 (by decide)
    proof35 := solve 35 (by decide)
    proof36 := solve 36 (by decide)
    proof37 := solve 37 (by decide)
    proof38 := solve 38 (by decide)
    proof39 := solve 39 (by decide)
    proof40 := solve 40 (by decide)
    proof41 := solve 41 (by decide)
    proof42 := solve 42 (by decide)
    proof43 := solve 43 (by decide)
    proof44 := solve 44 (by decide)
    proof45 := solve 45 (by decide)
    proof46 := solve 46 (by decide)
    proof47 := solve 47 (by decide)
    proof48 := solve 48 (by decide)
    proof49 := solve 49 (by decide)
    proof50 := solve 50 (by decide)
    proof51 := solve 51 (by decide)
    proof52 := solve 52 (by decide)
    proof53 := solve 53 (by decide)
    proof54 := solve 54 (by decide)
    proof55 := solve 55 (by decide)
    proof56 := solve 56 (by decide)
    proof57 := solve 57 (by decide)
    proof58 := solve 58 (by decide)
    proof59 := solve 59 (by decide)
    proof60 := solve 60 (by decide)
    proof61 := solve 61 (by decide)
    proof62 := solve 62 (by decide)
    proof63 := solve 63 (by decide)
    proof64 := solve 64 (by decide)
    proof65 := solve 65 (by decide)
    proof66 := solve 66 (by decide)
    proof67 := solve 67 (by decide)
    proof68 := solve 68 (by decide)
    proof69 := solve 69 (by decide)
    proof70 := solve 70 (by decide)
    proof71 := solve 71 (by decide)
    proof72 := solve 72 (by decide)
    proof73 := solve 73 (by decide)
    proof74 := solve 74 (by decide)
    proof75 := solve 75 (by decide)
    proof76 := solve 76 (by decide)
    proof77 := solve 77 (by decide)
    proof78 := solve 78 (by decide)
    proof79 := solve 79 (by decide)
    proof80 := solve 80 (by decide)
    proof81 := solve 81 (by decide)
    proof82 := solve 82 (by decide)
    proof83 := solve 83 (by decide)
    proof84 := solve 84 (by decide)
    proof85 := solve 85 (by decide)
    proof86 := solve 86 (by decide)
    proof87 := solve 87 (by decide)
    proof88 := solve 88 (by decide)
    proof89 := solve 89 (by decide)
    proof90 := solve 90 (by decide)
    proof91 := solve 91 (by decide)
    proof92 := solve 92 (by decide)
    proof93 := solve 93 (by decide)
    proof94 := solve 94 (by decide)
    proof95 := solve 95 (by decide)
    proof96 := solve 96 (by decide)
    proof97 := solve 97 (by decide)
    proof98 := solve 98 (by decide)
    proof99 := solve 99 (by decide)
    proof100 := solve 100 (by decide)
    proof101 := solve 101 (by decide)
    proof102 := solve 102 (by decide)
    proof103 := solve 103 (by decide)
    proof104 := solve 104 (by decide)
    proof105 := solve 105 (by decide)
    proof106 := solve 106 (by decide)
    proof107 := solve 107 (by decide)
    proof108 := solve 108 (by decide)
    proof109 := solve 109 (by decide)
  }

theorem Paid.finished {l : List ℕ} (h : Paid l) (all : ∀ i : Fin 110, i.val ∈ l) :
    AllSolved :=
  h.complete (fun i hi miss => (miss (all ⟨i,hi⟩)).elim)

end T22.Moment.Marked
