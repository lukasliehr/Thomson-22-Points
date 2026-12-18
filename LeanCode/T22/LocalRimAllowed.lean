import T22.LocalRimTransfer

/-! Refine the closed endpoints using the bit that supplied the route.
The upper contact threshold is strict on a forced insertion. -/
namespace T22.Labelled.Seal.Marked
open Endgame Census Moment.Interval Rank.Labels
open scoped RealInnerProductSpace
noncomputable section

def Forced (Y : Config) (q w : ℕ) : Prop :=
  ∀ i j, i < j → edge q i j = true → tag w i j = 22 → ⟪Y i,Y j⟫ < 0.475

variable {r : Row} {c : Condition} {w q : ℕ} {Y : Config} {i j k : Label}

theorem forced_of_check (h : Holds (marking r.mesh Y) c)
    (ok : Moment.Interval.check r c w = true) : Forced Y (graph r) w := by
  intro a b lt e he
  have h1 := allPairs_sound ok a b
  simp only [lt,e,if_true,Bool.and_eq_true] at h1
  have hu := h1.2
  have hk : (read w a b).shape.band.u = 475 := by
    change (Moment.Interval.entry (tag w a b)).band.u = 475
    rw [he]; rfl
  simp only [upperEdge,hk,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true] at hu
  rcases hu with (bad | ⟨_,h'⟩) | h'
  · contradiction
  · exact isInserted h h'
  · have hn : ¬ (475:ℝ) ≤ 1000*⟪Y a,Y b⟫ := of_decide_eq_false (seen h.2.1 h')
    linarith

def weakOK (n : ℕ) := Nat.blt n 24 || Nat.ble 34 n

def allowed (w : ℕ) (i j k : Label) : Option (Fin 3) → Bool
  | none => !(Nat.beq (tag w i j) 22 || Nat.beq (tag w i k) 22 || Nat.beq (tag w j k) 22)
  | some a => weakOK (if a.val=0 then tag w i j else if a.val=1 then tag w i k else tag w j k)

theorem lo_contact {d : ℕ} (lo : 24 ≤ d) (hi : d < 34) :
    0.475 ≤ (Moment.Interval.entry d).box.lo := by
  interval_cases d <;> norm_num [Moment.Interval.entry,Entry.box,entry24,entry25,entry26,entry27,entry28,
    entry29,entry30,entry31,entry32,entry33,Band.lo]

theorem weak_ok (s : Moment.Marked.Setup Y q w) (h : i < j) (e : ⟪Y i,Y j⟫ < 0.475) :
    weakOK (tag w i j) = true := by
  simp only [weakOK,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq]
  by_contra! h'
  have hh := (s.domain i j h).1
  exact e.not_ge ((lo_contact h'.1 h'.2).trans hh)

theorem allowed_actual (s : Moment.Marked.Setup Y q w) (f : Forced Y q w)
    (hij : i < j) (hjk : j < k) (hf : Strong.face q i j k = true) :
    allowed w i j k (split Y i j k) = true := by
  have hik := hij.trans hjk
  simp only [Strong.face,Bool.and_eq_true] at hf
  unfold split
  split_ifs with h g a
  · exact weak_ok s hij h
  · exact weak_ok s hik g
  · exact weak_ok s hjk a
  · have b (m : ℕ) (he : m ≠ 22) : Nat.beq m 22 = false :=
      Bool.eq_false_iff.mpr (fun e => he (Nat.eq_of_beq_eq_true e))
    simp only [allowed,b _ (fun e => h (f _ _ hij hf.1.1 e)),
      b _ (fun e => g (f _ _ hik hf.1.2 e)),b _ (fun e => a (f _ _ hjk hf.2 e))]
    rfl

end
end T22.Labelled.Seal.Marked
