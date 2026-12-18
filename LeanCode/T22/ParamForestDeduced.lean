import T22.ParamForestSeed

/-! A vertex needs at least four and at most seven surviving spokes.
These two counts propagate all the additional flags needed by the
conditional chart witnesses. Each inference is checked before the
next flag is used. -/
noncomputable section
namespace T22.Price.Chart.Forest
open Rank Rank.Labels
open Rank.Star (Marking)
open History

structure Deduction where
  i : Label
  j : Label
  weak : Bool

namespace History

def justified (q : ℕ) (P : History) (s : Deduction) : Bool :=
  if s.weak then
    candidate q P s.i s.j && Nat.ble (Nat.add 7 (tally (candidate q P s.i))) (Speed.degree q s.i)
  else
    !(P.on s.i s.j) && Nat.ble (Speed.degree q s.i) (Nat.add 4 (tally (P.on s.i)))

def validates (q : ℕ) (L : Limits) : List Deduction → History → Bool
  | [], P => test q P L
  | s::ss, P => justified q P s && validates q L ss (pin P s.i s.j s.weak)

variable {q : ℕ} {P : History} {D : Cell} {W : Marking}

theorem step (hg : q < 2^234) (h : P.Encloses q D) {s : Deduction}
    (e : justified q P s = true) :
    (P.pin s.i s.j s.weak).Encloses q D := by
  apply add_pin h
  intro W hw
  have hlo := (hw.1.localChoice s.i).2.2.1
  have hhi := (hw.1.localChoice s.i).2.2.2.1
  by_cases weak : s.weak = true
  · rw [weak]
    simp only [justified,weak,if_true,Bool.and_eq_true,Nat.ble_eq,Speed.degree_eq hg,Nat.add_eq] at e
    by_contra miss
    have ht := tally_strict (x := mark W s.i) (y := candidate q P s.i)
      (fun _ hm => necessary hg h hw hm) (Bool.eq_false_iff.mpr miss) e.1
    rw [marked_tally] at ht
    omega
  · rw [Bool.eq_false_iff.mpr weak]
    simp only [justified,if_neg weak,Bool.and_eq_true,Nat.ble_eq,Speed.degree_eq hg,Nat.add_eq,
      Bool.not_eq_true'] at e
    apply Bool.eq_false_iff.mpr
    intro bad
    have ht := tally_strict ((h W hw).1 s.i) e.1 bad
    rw [marked_tally] at ht
    omega

theorem closure {L : Limits} (hg : q < 2^234) (h : P.Encloses q D)
    (xs : List Deduction) (e : validates q L xs P = true) : L.covers q D := by
  induction xs generalizing P with
  | nil => exact covers hg h e
  | cons s ss ih =>
    rw [validates,Bool.and_eq_true] at e
    exact ih (step hg h e.1) e.2

end History

def Good (q : ℕ) (P : History) : Prop := ∀ D, P.Encloses q D → Cell.Closed q D

variable {q : ℕ} {P : History}

theorem flag (i j : Label) (left : Good q (P.pin i j true))
    (right : Good q (P.pin i j false)) : Good q P :=
  fun D h => Cell.Closed.flag i j (right _ (flagged h i j false)) (left _ (flagged h i j true))

theorem cut (i j : Label) (k : ℕ) (low : Good q (P.bound i j k false))
    (high : Good q (P.bound i j k true)) : Good q P :=
  fun D h => Cell.Closed.cut i j (limit q i j k)
    (low _ (clipped h i j k false)) (high _ (clipped h i j k true))

theorem Good.done (h : Good q History.start) : Cell.Closed q Cell.start :=
  h _ (initial q)

end T22.Price.Chart.Forest
#print axioms T22.Price.Chart.Forest.History.closure
