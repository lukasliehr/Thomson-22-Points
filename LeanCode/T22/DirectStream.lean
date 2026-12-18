import T22.DirectQuick
import T22.Pools

/-! Partition by graph identity. Ties or missing rows have to pass an
actual certificate test. Blocks can be verified in any order. -/
namespace T22.Census
open Rank.Direct

def Priced (q : Nat) := ∃ x h, Row.check ⟨q,x,h⟩ = true
def Covered (q : Nat) := residual.has q ∨ Priced q
def Segment (p : Stream) (i n : Nat) := ∀ k, i ≤ k → k < i+n → Covered (p.row k)

theorem Segment.join {p : Stream} {i a b : Nat} (x : Segment p i a)
    (y : Segment p (i+a) b) : Segment p i (a+b) :=
  fun k l h => if e : k < i+a then x _ l e else y _ (Nat.le_of_not_gt e) (by omega)

theorem Stream.row_eq {p : Stream} {i : Nat} (h : i < p.size) : p.has (p.row i) :=
  ⟨i,h,rfl⟩

def SignedPass : Prop := ∀ p ∈ pools, Segment p 0 p.size

theorem SignedPass.retained {Y : Config} {q : Nat} (h : SignedPass)
    (he : Envelope) (hy : admissible Y) (hs : Stationary Y)
    (hm : Rank.Mesh Y q) (ht : Rank.TripleSum.Four q Y)
    (hu : energy Y ≤ 185.28753615) (hq : afterScalar q) : residual.has q :=
  let ⟨p,hp,k,hk,eq⟩ := hq
  have r : Covered q := eq ▸ h p hp k (Nat.zero_le k) (by simpa using hk)
  r.elim id fun ⟨x,w,ok⟩ =>
    False.elim ((exclusion (r := ⟨q,x,w⟩) (Row.sound ok) he hy hs hm ht).not_ge
      (hu.trans (by norm_num)))

end T22.Census
