import T22.RankCalExtra

namespace T22.Price.Cal
structure Approved (u : Item) : Prop where
  valid : u.v.valid
  short : u.d < 49
  width : fitsExtra u.u = true
  interp : Square.test u.poly u.v = true
  checked : Coeff.extraTest u = true

theorem Approved.choose {u v : Item} (b : Bool) (hu : Approved u) (hv : Approved v) :
    Approved (if b then u else v) := by split <;> assumption
end T22.Price.Cal
