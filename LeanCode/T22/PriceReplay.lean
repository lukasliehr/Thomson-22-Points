import T22.PricePairKernel
import T22.PriceStarKernel

/-! Closed checker for one labelled price certificate. The 234-bit
graph6 code is an input to every state and star check. -/
noncomputable section
namespace T22.Price.Replay
open Rank Rank.Labels CAP CAP.Enum

def checkPairs (q : ℕ) (p : Payload) :=
  allPairs fun i j => !(Nat.blt i.val j.val) || testPair q p (matrix p) i j

def checkStars (q : ℕ) (p : Payload) := allV (checkStar (record p) q)

def checkTotal (p : Payload) :=
  decide (18528753615*2^56 < 100000000*amount p (matrix p))

def check (q : ℕ) (p : Payload) :=
  checkTotal p && checkStars q p && checkPairs q p

theorem valid {q : ℕ} {p : Payload} (h : check q p = true) : Valid q (record p) :=
  let ⟨ht,hp⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hv,hs⟩ := Bool.and_eq_true_iff.mp ht
  ⟨⟨Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _⟩,
   fun i j hij z hz =>
     have hraw := ((Bool.or_eq_true _ _).mp (allPairs_sound hp i j)).resolve_left
        (fun f => Bool.false_ne_true (((Bool.not_eq_true' _).mp f).symm.trans (Nat.blt_eq.mpr hij)))
     have e := test_sound hraw z hz
     by simpa only [lane,get_eq] using e,
   fun i _ a => checkStar_sound (allV_sound hs i) a,
   by simpa only [checkTotal,amount_eq,decide_eq_true_eq] using hv⟩

theorem witness {q : ℕ} {p : Payload} (h : check q p = true) : ∃ w, Valid q w :=
  ⟨_, valid h⟩

end T22.Price.Replay
