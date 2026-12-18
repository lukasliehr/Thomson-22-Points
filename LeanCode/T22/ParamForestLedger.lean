import T22.ParamForestProof
import T22.PriceWeak

/-! Reassemble the proved trees by their original weak-bank indices.
The masks, not a supplied list of indices, determine what must be proved. -/
namespace T22.Price.Chart.Forest.Ledger
open CAP CAP.Enum Stages

def Window (src dst a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → src.testBit i = true → dst.testBit i = false →
    Cell.Closed (Census.weak.row i) Cell.start

def From (src dst a : ℕ) := Window src dst a Census.weak.size

noncomputable def alone (src dst a b k : ℕ) :=
  allBelow (fun j => !src.testBit (a+j) || dst.testBit (a+j) || Nat.beq (a+j) k) (b-a)

variable {src dst a b c k : ℕ}

theorem leaf (h : Cell.Closed (Census.weak.row k) Cell.start)
    (e : alone src dst a b k = true) : Window src dst a b :=
  fun i l u ha hb =>
    have r := (allBelow_iff _ _).mp e (i-a) (by omega)
    by
      simp only [Nat.add_sub_of_le l,ha,hb,Bool.not_true,Bool.false_or,Nat.beq_eq] at r
      exact r.symm ▸ h

theorem append (x : Window src dst a b) (y : Window src dst b c) :
    Window src dst a c :=
  fun i hi hj => if e : i < b then x i hi e else y i (le_of_not_gt e) hj

theorem close (x : Window src dst 0 b) (y : From src dst b) : ChartPass src dst :=
  fun i hi => append x y i (Nat.zero_le _) hi

end T22.Price.Chart.Forest.Ledger
