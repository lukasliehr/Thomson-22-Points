import T22.PriceFresh
import T22.RefStarsPairs

/-! Keep the selected Bernstein domain as a literal index throughout
the seven-column direct comparison. -/
noncomputable section
namespace T22.Price.Fresh
open CAP CAP.Enum Census Replay Chunk

def quick (q : ℕ) (p : Payload) (w : ℕ) :=
  Nat.blt q (Nat.shiftLeft 1 234) && Speed.total p &&
    RefStars.stars q p w && RefPairs.allOK q p

def quickRow (e : Entry) := frcN (split.row e.1) fun g => quick g e.2.2 e.2.1

def quickBlock (a b : ℕ) (xs : List Entry) :=
  Nat.beq (ids a xs) ((Dispatch.smallMask >>> a) &&& CAP.mask (b-a)) &&
    allList (fun e => Nat.ble a e.1 && quickRow e) xs

theorem quickPaid {a b : ℕ} {xs : List Entry} (h : quickBlock a b xs = true) :
    Small.Window a b :=
  paid (xs := xs) (by simpa only [quickBlock,direct,quickRow,directRow,quick,first,RefPairs.allOK_eq] using h)

end T22.Price.Fresh
#print axioms T22.Price.Fresh.quickPaid
