import T22.PriceChartTileSound
import T22.PriceChartBook
import T22.RefStars
import T22.PriceIncome

/-! The fast star filter, affine tensor screen and every box falling
through to the exact subdivision are tied to the same ticket. -/
noncomputable section
namespace T22.Price.Chart.Book
open CAP CAP.Enum Batch

def tiled := Fast.rig Tile.check

def ticketOK (q : ℕ) (d : Detail) (addr : ℕ) :=
  Nat.blt q (Nat.shiftLeft 1 234) && Nonedge.Input.valid q d.input &&
    RefStars.stars q d.input.base addr &&
    decide (18528753615*2^56 < 100000000*d.amount)

variable {d : Detail} {q i z : ℕ}

theorem ticket_ok (h : ticketOK q d z = true) : d.valid q z = true :=
  let ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
  let ⟨x,y⟩ := Bool.and_eq_true_iff.mp s
  have hq := (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp x).1).trans_eq (Nat.one_shiftLeft _)
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨x,RefStars.sound hq y⟩,t⟩

theorem reduced (h : ticketOK (Census.weak.row i) d z = true)
    (t : Done tiled (Census.weak.row i) d 0 22) : Receipt i :=
  have h0 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2
  ⟨_,_,ticket_ok h,Fast.tested Tile.sound h0 (completed t)⟩

end T22.Price.Chart.Book
#print axioms T22.Price.Chart.Book.reduced
