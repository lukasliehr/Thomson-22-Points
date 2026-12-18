import T22.FaceSolidSum
import T22.RankSolidAll
import T22.MomentSixFinish

namespace T22.Census
open Labelled.Seal

theorem strong2 {Y : Config}
    (hs : State Y (strong.row 2)) (hp : Price.Compatible Y (strong.row 2))
    (hf : Full Y (strong.row 2)) (hn : Packed.Bern.Nonedges Y (strong.row 2))
    (ha : Strong.Angles (strong.row 2) Y) (hv : Drawing.Numerical Y) :
    ceiling < energy Y :=
  Solid.exclude hs hp hf hn ha (solid_ascending hs hp hf hn)
    (Moment.QuadCharge.total_bound hs hp hf hn hv)

end T22.Census
#print axioms T22.Census.strong2
