import T22.ParamForestLeaf
import T22.ParamForestDeduced
import T22.PriceChartForestFast
import T22.ParamChartTicket

/-! A leaf's certificate refers to the same graph and accumulated
conditions as the tree node. Each triangle chunk has a separate kernel
check to keep memory bounded. -/
namespace T22.Price.Chart.Forest

theorem receipt {P : History} {q : ℕ} {L : Limits} {xs : List Deduction} {t : Detail × ℕ}
    (h : History.validates q L xs P = true) (hp : paid q L t.1 t.2 = true)
    (ha : Done q L t.1 0 22) : Good q P :=
  have hq := Outer.graph (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).1).2
  fun _ hd => accept (History.closure hq hd xs h) hp (completed hq ha)

end T22.Price.Chart.Forest
#print axioms T22.Price.Chart.Forest.receipt
