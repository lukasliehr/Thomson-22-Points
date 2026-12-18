import T22.SplitFamilies
import CAPNumeral.Hex

/-! A variable-length input of link masks and permutation witnesses.
The labels of successive pivots are direct offsets. The parser is total
and untrusted as a producer of proposals. Every resulting split is still
checked, even when two offsets coincide. -/
noncomputable section
namespace T22.Split.Layers
open CAP CAP.Enum T22.Rank.Labels

def packetRing (z : ℕ) : Ring :=
  let d := Nat.land 31 z
  let w := Nat.shiftRight z 5
  let jump := Nat.add 110 (Nat.mul 26
    (Nat.div (Nat.mul (Nat.sub d 1) (Nat.sub d 2)) 2))
  ⟨d,⟨if Nat.beq d 0 then w else Nat.shiftRight w jump,w⟩,[]⟩

def packet (n z : ℕ) : Row :=
  let w := Nat.shiftRight z 718
  ⟨Nat.land z (mask 718), (List.range n).map fun j =>
    packetRing (Nat.shiftRight w (slot 16 w j))⟩

def compact (b : Bank) (n z : ℕ) :=
  use (Nat.land z (mask 718)) fun q =>
  use (Nat.shiftRight z 718) fun w =>
    ready q && allBelow (fun j => use (Nat.shiftRight w (slot 16 w j)) fun u =>
      family b q n (vertex j) (packetRing u)) n

theorem compact_sound (b : Bank) (n z : ℕ) (h : compact b n z = true) :
    families b n (packet n z) = true := by
  simp only [compact,use_eq,Bool.and_eq_true,allBelow_iff] at h
  exact Bool.and_eq_true_iff.mpr ⟨h.1,(allBelow_iff _ _).mpr fun j hj =>
    by simpa only [packet,List.getElem?_map,
      List.getElem?_eq_getElem (show j < (List.range n).length by simpa using hj),
      List.getElem_range, Option.map_some] using h.2 j hj⟩

def wordGraph (z : ℕ) := Nat.land z (mask 718)

theorem compact_block {b : Bank} {n : Nat} {l : List Nat}
    (h : allList (compact b n) l = true) :
    Shared n (l.map wordGraph) b :=
  fun _ hg =>
    let ⟨z,hz,e⟩ := List.mem_map.mp hg
    ⟨packet n z,e,compact_sound b n z ((allList_iff _ _).mp h _ hz)⟩

end T22.Split.Layers
