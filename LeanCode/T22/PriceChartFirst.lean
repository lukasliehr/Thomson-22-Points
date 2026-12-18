import T22.PriceChartBook
import T22.PriceChartFull5

namespace T22.Price.Chart.Book

theorem first : Window 0 8 :=
  have h := Sample5.paid
  have hg := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  have e := Batch.order ((Nat.blt_eq.mp hg).trans_eq (Nat.one_shiftLeft _)) Sample5.checked
  leaf (k := 5) ⟨_,_,h,e⟩ (by decide +kernel)

end T22.Price.Chart.Book
#print axioms T22.Price.Chart.Book.first
