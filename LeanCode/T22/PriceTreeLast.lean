import T22.PriceTreeCuts
import T22.PriceTreeDeep
import T22.PriceTreeSlices

/-! A fully traversed bank leaves an empty set of pending prices.
A mesh that contradicts a proven necessary condition can be removed
from a traversed prefix before considering its individual branches. -/
noncomputable section
namespace T22.Price.Trees
open CAP CAP.Enum Chart.Forest Stages
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000

theorem nothing {xs : Bank} (h : xs.all (fun e => Nat.blt e.1 16060) = true) :
    Due xs 16060 :=
  fun _ _ e t => ((Nat.blt_eq.mp (List.all_eq_true.mp h _ e)).not_ge t).elim

theorem cuts_end : Due cuts 16060 := nothing (by decide +kernel)
theorem deep_end : Due deep 16060 := nothing (by decide +kernel)
theorem slices_end : Due slices 16060 := nothing (by decide +kernel)
theorem charts_end : Chart.Book.From 16060 :=
  fun i lo hi => ((show i < 16060 from hi).not_ge lo).elim

theorem bypass {src dst a b k : ℕ} (h : ¬ Trim.Fits (Census.weak.row k))
    (e : Ledger.alone src dst a b k = true) : Window src dst a b :=
  fun i l u ha hb p =>
    have r := (allBelow_iff _ _).mp e (i-a) (by omega)
    by
      simp only [Nat.add_sub_of_le l,ha,hb,Bool.not_true,Bool.false_or,Nat.beq_eq] at r
      exact (h (r ▸ p.fits)).elim

end T22.Price.Trees
#print axioms T22.Price.Trees.cuts_end
