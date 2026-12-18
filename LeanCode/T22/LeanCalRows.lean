import T22.LeanCalPage0000
import T22.LeanCalPage0012
import T22.LeanCalPage0072
import T22.LeanCalPage0132
import T22.LeanCalPage0192
import T22.LeanCalPage0252
import T22.LeanCalPage0312
import T22.LeanCalPage0372
import T22.LeanCalPage0432
import T22.LeanCalPage0492
import T22.LeanCalPage0552
import T22.LeanCalPage0612
import T22.LeanCalPage0672
import T22.LeanCalPage0732
import T22.LeanCalPage0792
import T22.LeanCalPage0852
import T22.LeanCalPage0912
import T22.LeanCalPage0972
import T22.LeanCalPage1032
import T22.LeanCalPage1092
import T22.LeanCalPage1152
import T22.LeanCalPage1212
import T22.LeanCalPage1272

namespace T22.Price.Cal.Compact
theorem complete : Window 0 16060 :=
  (join (join (join (join page0000 page0012) (join page0072 (join page0132 page0192))) (join (join page0252 (join page0312 page0372)) (join page0432 (join page0492 page0552)))) (join (join (join page0612 (join page0672 page0732)) (join page0792 (join page0852 page0912))) (join (join page0972 (join page1032 page1092)) (join page1152 (join page1212 page1272)))))
end T22.Price.Cal.Compact
#print axioms T22.Price.Cal.Compact.complete
