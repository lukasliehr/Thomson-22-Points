import T22.LocalRimKernel
import CAPNumeral.Hex

/-! Compact payload used by the marked split comparisons. Empty
matrix slots encode the zero Gram factor. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open CAP

structure RimStore where
  edgeKey : ℕ
  shell : List ℕ
  vertex : List ℕ
  border : List Border
  reverse : List ℕ
  partKey : List ℕ
  grams : List (List ℕ)

namespace RimStore
variable (r : RimStore)
def loc (i j : Label) := CAP.slot 6 r.edgeKey (22*i.val+j.val)
def block (i j : Label) (k : ℕ) := CAP.slot 480 (r.shell.getD (r.loc i j) 0) k

def getPart (i j k : Label) (p : Option (Fin 3)) :=
  let u := 4*(22*j.val+k.val)+p.elim 0 (fun v => v.val+1)
  Factory.pick r.grams (CAP.slot 8 (r.partKey.getD i.val 0) u)

def make : Extra where
  transfer := ⟨fun i j => r.block i j 0,fun i j => r.block i j 1⟩
  offset i j := r.block i j 2
  star i p := r.vertex.getD (2*i.val+p.toNat) 0
  rim i j := r.border.getD (r.loc i j)
    ⟨0,0,⟨0,0,0⟩,0,0,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
  rev i j k := CAP.slot 3 (r.reverse.getD i.val 0) (22*j.val+k.val)
  localSq := r.getPart

end RimStore
end T22.Labelled.Seal.Marked
