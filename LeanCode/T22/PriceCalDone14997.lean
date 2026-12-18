import T22.PriceCalRange
import T22.PriceCalPart09686
import T22.PriceCalPart09710
import T22.PriceCalPart09734
import T22.PriceCalPart09758
import T22.PriceCalPart09782
import T22.PriceCalPart09806
import T22.PriceCalPart09830
import T22.PriceCalPart09854
import T22.PriceCalPart09878
import T22.PriceCalPart09902
import T22.PriceCalPart09926
import T22.PriceCalPart09950
import T22.PriceCalPart09974
import T22.PriceCalPart09998
import T22.PriceCalPart10022
import T22.PriceCalPart10046
import T22.PriceCalPart10070
import T22.PriceCalPart10094
import T22.PriceCalPart10118
import T22.PriceCalPart10142
import T22.PriceCalPart10166
import T22.PriceCalPart10190
import T22.PriceCalPart10214
import T22.PriceCalPart10238
import T22.PriceCalPart10262
import T22.PriceCalPart10286
import T22.PriceCalPart10310

namespace T22.Price.Cal.Batch
theorem complete14997 : Window 14997 16060 :=
  (join (join (join (join part09686 (join part09710 part09734)) (join part09758 (join part09782 part09806))) (join (join part09830 (join part09854 part09878)) (join (join part09902 part09926) (join part09950 part09974)))) (join (join (join part09998 (join part10022 part10046)) (join (join part10070 part10094) (join part10118 part10142))) (join (join part10166 (join part10190 part10214)) (join (join part10238 part10262) (join part10286 part10310)))))

theorem remaining14997 (h : Until 14997) : Checks :=
  finish complete14997 h
end T22.Price.Cal.Batch
