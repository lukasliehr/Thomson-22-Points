import T22.LocalStrongPackedBern
import T22.LocalStrongPackedColumns

namespace T22.Packed.Bern

noncomputable section

abbrev Key := Option (Fin 7)
abbrev Data := ℕ → Key → ℤ

def checkSegment (f : Data) (start : ℕ) (a b : ℤ) : Bool :=
  decide (0 < a ∧ a < b) &&
  decide (∀ i : Fin 16, 0 < denom a b i ∧ ∀ k : Key,
    f (i.val + start) k * denom a b i ≤ 2^26 * num a b k i ∧
    2^26 * num a b k i ≤ (f (i.val + start) k + 1) * denom a b i)

def endpoint (m : ℕ) (x y : ℤ) (s : ℕ) : ℤ := 64*x + (y-x)*(64/m:ℕ)*s

def checkRows (m : ℕ) (f : Data) (x y : ℤ) : Bool :=
  decide (∀ s : Fin m, checkSegment f (s.val*16)
    (endpoint m x y s.val) (endpoint m x y (s.val+1)) = true)

end
end T22.Packed.Bern
