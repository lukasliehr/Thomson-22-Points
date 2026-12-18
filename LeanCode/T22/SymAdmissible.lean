import T22.Formula
import T22.FaceBounds

namespace T22

theorem admissible_P {s : ℝ} (hs : s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000)) :
    admissible (P s) :=
  Face.admissible_of_unit hs (Spectrum.unit s)

end T22
