import T22.LocalAngleModel

/-! A common univariate lower support for the contact terms. -/
namespace T22.Strong.Model
open Finset CAP.Wsos
noncomputable section

def fdata : ℕ := 0x8000000b0d9e9c800000322732f9800000e4a6780880000418877088800012ebb4575a8000583d83ab5d8001a0d5cbadad8007d545f9628e8026c02320c72a80c9315e5cb874848756c37d6b7d937bb1ce6125bc

def fnum (i : ℕ) : ℤ := (CAP.slot 56 fdata i : ℤ) - 2^55
def estimate (x : ℝ) : ℝ := (∑ i ∈ range 12, (fnum i : ℝ) * tV (unit x) i) / 2^52

def Lower : Prop := ∀ x ∈ Set.Icc (0.475:ℝ) 0.795,
    estimate x - 1/2^24 ≤ (Real.sqrt (2-2*x))⁻¹

end
end T22.Strong.Model
