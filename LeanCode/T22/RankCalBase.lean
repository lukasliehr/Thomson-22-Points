import T22.RankCalCertified
import T22.RankCalData

noncomputable section
namespace T22.Price.Cal
structure Accurate (d : ℕ) : Prop where
  lo : (basis d).lo = (Lanes.shared d).lo
  hi : (basis d).hi = (Lanes.shared d).hi
  narrow : Coeff.narrow (basis d)
  base : fits (basis d).q = true
  coeff : ∀ i, fits ((basis d).p i) = true
  good : Core.Good (basis d)
end T22.Price.Cal
