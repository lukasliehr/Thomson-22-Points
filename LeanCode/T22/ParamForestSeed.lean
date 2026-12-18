import T22.ParamForestHistory
import T22.PriceSpeed

/-! Conservative projections of a cut path. A forced weak spoke rules
out either adjacent spoke of a triangle. If twelve oriented spokes are
already forced, there is no further weak edge. -/
noncomputable section
namespace T22.Price.Chart.Forest.History
open CAP CAP.Enum Finset Rank Rank.Labels
open Rank.Star (Marking)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

def tally (x : Label → Bool) := Lanes.add (fun i => (x i).toNat)
def filled (P : History) := Nat.ble 12 (Lanes.add (fun i => tally (P.on i)))

def room (q : ℕ) (P : History) (i j : Label) :=
  allV fun k => !(edge q j k && P.on i k)

def candidate (q : ℕ) (P : History) (i j : Label) : Bool :=
  edge q i j && P.free i j && Nat.beq (P.lo i j) 0 &&
    !Nat.beq (Speed.degree q i) 4 && !Nat.beq (Speed.degree q j) 4 &&
    room q P i j && room q P j i

def test (q : ℕ) (P : History) (L : Limits) :=
  allPairs fun i j =>
    (!L.required i j || P.on i j) &&
    (L.allowed i j || !candidate q P i j || (filled P && !P.on i j)) &&
    Nat.beq (L.begin i j) (P.lo i j) && Nat.beq (L.stop i j) (P.hi i j)

variable {q : ℕ} {P : History} {D : Cell} {W : Marking} {i j : Label}

theorem tally_eq (x : Label → Bool) : tally x = ∑ i, (x i).toNat := Lanes.add_spec _

theorem marked_tally (W : Marking) (i : Label) : tally (mark W i) = (W i).card := by
  rw [tally_eq]
  calc
    _ = ∑ j, if j ∈ W i then 1 else 0 :=
      sum_congr rfl (fun j _ => by by_cases h : j ∈ W i <;> simp [mark,h])
    _ = _ := by simp

theorem tally_mono {x y : Label → Bool} (h : ∀ i, x i = true → y i = true) :
    tally x ≤ tally y := by
  rw [tally_eq,tally_eq]
  refine sum_le_sum fun i _ => ?_
  by_cases hx : x i = true
  · rw [hx,h i hx]
  · simp [Bool.eq_false_iff.mpr hx]

theorem tally_strict {x y : Label → Bool} (h : ∀ i, x i = true → y i = true)
    (hx : x i = false) (hy : y i = true) : tally x < tally y := by
  rw [tally_eq,tally_eq]
  apply sum_lt_sum
  · intro j _
    by_cases a : x j = true
    · rw [a,h j a]
    · simp [Bool.eq_false_iff.mpr a]
  · exact ⟨i,mem_univ _,by rw [hx,hy];decide⟩

theorem saturated (hc : Encloses P q D) (hw : D.PossibleIn q W) (hf : filled P = true)
    (h : mark W i j = true) : P.on i j = true := by
  have he := (hc W hw).1
  have hm := Nat.ble_eq.mp hf
  rw [Lanes.add_spec] at hm
  by_contra no
  have lt : (∑ k, tally (P.on k)) < ∑ k, tally (mark W k) :=
    sum_lt_sum (fun k _ => tally_mono (he k))
      ⟨i,mem_univ _,tally_strict (he i) (Bool.eq_false_iff.mpr no) h⟩
  simp only [marked_tally] at lt
  exact (not_lt.mpr hw.1.most) (hm.trans_lt lt)

theorem no_joint (hc : Encloses P q D) (hw : D.PossibleIn q W)
    (h : mark W i j = true) : room q P i j = true := by
  unfold room allV
  apply (allBelow_iff _ _).mpr
  intro k _
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  exact Bool.false_ne_true ((hw.1.joint a h).symm.trans ((hc W hw).1 _ _ b))

theorem necessary (hg : q < 2^234) (hc : Encloses P q D)
    (hw : D.PossibleIn q W) (h : mark W i j = true) : candidate q P i j = true := by
  have he : edge q i j = true := (mem_filter.mp ((hw.1.localChoice i).1 (marked.mp h))).2
  have ne := different he
  have ha := (hw.1.allowed ne).2.2.2 h
  have low : P.lo i j = 0 := by
    obtain ⟨t,ht,hf⟩ := hw.2.2 i j ne
    rcases ((hc W hw).2.2 i j ne t ht hf).1 with hl|hl
    · exact hl
    have hu : t ≤ 0.475 := by
      simpa only [TypeKey.upper,select,he,if_true,mark,marked.mp h,decide_true] using
        (show t ≤ (select q W i j).upper from hf.2)
    rw [limit,if_pos he] at hl
    by_contra hn
    have hp : (0:ℝ) < P.lo i j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    linarith
  have r : mark W j i = true := (mark_rev hw.1 j i).trans h
  simp only [candidate,he,(hc W hw).2.1 i j h,low,Speed.degree_eq hg,Bool.and_eq_true,
    Bool.not_eq_true',Nat.beq_eq,no_joint hc hw h,no_joint hc hw r]
  simp [Bool.eq_false_iff,Nat.beq_eq,ha.1,ha.2]

theorem covers {L : Limits} (hg : q < 2^234) (hc : Encloses P q D)
    (h : test q P L = true) : L.covers q D := by
  have good (i j : Label) := allPairs_sound h i j
  intro W hw
  refine ⟨fun i j e => ?_,fun i j e => ?_,fun i j ne t ht hf => ?_⟩
  · have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (good i j)).1).1).1
    exact (hc W hw).1 _ _ (by simpa only [e,Bool.not_true,Bool.false_or] using a)
  · have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (good i j)).1).1).2
    simp only [necessary hg hc hw e,Bool.not_true,Bool.or_false,Bool.or_eq_true,
      Bool.and_eq_true,Bool.not_eq_true'] at a
    exact a.resolve_right (fun k => Bool.false_ne_true (k.2.symm.trans (saturated hc hw k.1 e)))
  · have a := Bool.and_eq_true_iff.mp (good i j)
    rw [Limits.inside,Nat.beq_eq.mp (Bool.and_eq_true_iff.mp a.1).2,Nat.beq_eq.mp a.2]
    exact (hc W hw).2.2 i j ne t ht hf

end T22.Price.Chart.Forest.History
