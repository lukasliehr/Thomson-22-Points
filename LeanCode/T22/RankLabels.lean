import CAP.Enum.ListSound
import Mathlib.Logic.Equiv.Defs

/-! Graph6 adjacency and loop checks for Section 5. -/
namespace T22.Rank.Labels

open CAP.Enum
noncomputable section

abbrev Vertex := Fin 22
abbrev Pair := Vertex × Vertex

def vertex (n : Nat) : Vertex := ⟨n % 22, Nat.mod_lt _ (by decide)⟩

def allV (test : Vertex → Bool) : Bool :=
  allBelow (fun i => test (vertex i)) 22

theorem allV_sound {f : Vertex → Bool} (h : allV f = true) (i : Vertex) : f i = true := by
  simpa [vertex, Nat.mod_eq_of_lt i.isLt] using (allBelow_iff _ _).mp h i.val i.isLt

def allPairs (test : Vertex → Vertex → Bool) : Bool := allV fun i => allV (test i)

theorem allPairs_sound {f : Vertex → Vertex → Bool} (h : allPairs f = true)
    (i j : Vertex) : f i j = true := allV_sound (allV_sound h i) j

/-- For i < j the graph6 bit is at position i+j(j−1)/2, counted from the left.
There are 231 bits and three trailing zeros. -/
def upper (g i j : Nat) : Bool :=
  Nat.beq (Nat.land 1 (Nat.shiftRight g (233 - (i + j * (j - 1) / 2)))) 1

def edge (g : Nat) (i j : Vertex) : Bool :=
  if Nat.blt i.val j.val then upper g i.val j.val else
    Nat.blt j.val i.val && upper g j.val i.val

end
end T22.Rank.Labels
