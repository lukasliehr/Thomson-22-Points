import T22.PriceCalReplay
import T22.PriceStages

/-! The scalar correction is the same for every assignment to one
completed graph. Marking prices and all local stars are unchanged. -/
noncomputable section
namespace T22.Price.Cal.Batch
open Rank Rank.Labels CAP CAP.Enum Replay

def amountOK (p : Payload) :=
  decide (18528753615*2^56 <
    100000000*(Replay.amount p (matrix p) + 3*2^16*Cal.constant))

def all (q : ℕ) (p : Payload) (w : ℕ) :=
  Nat.blt q (Nat.shiftLeft 1 234) && amountOK p && Speed.stars q p w &&
    allPairs (fun i j => !(Nat.blt i.val j.val) || testPair q p (matrix p) i j)

theorem checked {q : ℕ} {p : Payload} {w : ℕ} (h : all q p w = true) :
    Cal.Valid q (Replay.record p) :=
  let ⟨k,e⟩ := Bool.and_eq_true_iff.mp h
  let ⟨d,s⟩ := Bool.and_eq_true_iff.mp k
  let ⟨b,tp⟩ := Bool.and_eq_true_iff.mp d
  have hg : q < 2^234 := (Nat.blt_eq.mp b).trans_eq (Nat.one_shiftLeft _)
  ⟨⟨Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _⟩,
   fun i j hij =>
     have raw := ((Bool.or_eq_true _ _).mp (allPairs_sound e i j)).resolve_left
        (fun f => Bool.false_ne_true (((Bool.not_eq_true' _).mp f).symm.trans (Nat.blt_eq.mpr hij)))
     pair_sound raw,
   Speed.ok hg s,
   by simpa only [amountOK,amount_eq,decide_eq_true_eq] using tp⟩

def Checks := ∀ i < Census.weak.size, Stages.after_global.testBit i = false →
  ∃ w, Cal.Valid (Census.weak.row i) w

theorem all_calibrated (bank : Bank) (h : Checks) :
    ∀ i < Census.weak.size, Stages.after_global.testBit i = false →
      ∃ s, Calibrated (Census.weak.row i) s :=
  fun i hi he => let ⟨_,hw⟩ := h i hi he
                 ⟨_,calibrated bank hw⟩

end T22.Price.Cal.Batch
