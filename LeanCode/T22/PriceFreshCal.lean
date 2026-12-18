import T22.PriceFresh
import T22.RefStarsCal

/-! Keep the selected Bernstein domain as a literal index throughout
the calibrated comparison. -/
noncomputable section
namespace T22.Price.Fresh
open CAP CAP.Enum Census Replay Chunk

def cached (q : ℕ) (p : Payload) (w : ℕ) :=
  Nat.blt q (Nat.shiftLeft 1 234) && Cal.Light.total p &&
    RefStars.stars q p w && RefCal.allOK q p

def calRow (e : Entry) := frcN (weak.row e.1) fun g => cached g e.2.2 e.2.1

def calBlock (a b : ℕ) (xs : List Entry) :=
  Nat.beq (ids a xs) (Cal.Batch.requested a b) &&
    allList (fun e => Nat.ble a e.1 && calRow e) xs

theorem calPaid {a b : ℕ} {xs : List Entry} (h : calBlock a b xs = true) :
    Cal.Batch.Window a b :=
  calibrated (xs := xs) (by simpa only [calBlock,follow,calRow,laterRow,cached,later,RefCal.allOK_eq] using h)

end T22.Price.Fresh
#print axioms T22.Price.Fresh.calPaid
