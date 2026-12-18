import T22.ParamOuter
import T22.ParamChordData
import T22.PriceCalPacked

/-! A compact comparison of the 640 zonal price rows and the two
additional chord lengths. Both length columns are stored as complements. -/
noncomputable section
namespace T22.Price.Chart.Nonedge
open CAP Rank.Labels Finset
open Rank (pairs Label)
open Lanes (Order Box add)

def offset (z : Order → ℤ) (m : ℤ) (A B : ℕ) : ℤ :=
  2^63 - m - (Cal.mass z : ℤ)*2^28 - ((A:ℤ)+B)*(2^29-1)

def packedWord (z : Order → ℤ) (m : ℤ) (b : Box) (I : Info) (A B : ℕ) : ℕ :=
  (offset z m A B).toNat * ones 64 640 +
    (2^30*b.q + add fun i => (z i).natAbs * Cal.flip (z i) (b.p i)) +
      (A*I.upper + B*I.lower)

def check (z : Order → ℤ) (m : ℤ) (d A B : ℕ) : Bool :=
  Nat.ble 4 d && Nat.blt d 49 && decide (0 ≤ offset z m A B) &&
  Nat.blt ((offset z m A B).toNat + Cal.mass z*2^29 + (A+B)*2^29) (1 <<< 64) &&
  Nat.beq (packedWord z m (Cal.basis d) (info d) A B &&& ((2^64-2^63)*ones 64 640))
    (2^63 * ones 64 640)

def routedNorm (f : Label → Label → V) (q : ℕ) (p : Plan) (i j : Label) : ℝ :=
  pairs fun k l =>
    if edge q k l = true ∧ p.fst k l = i ∧ p.snd k l = j then ‖f k l‖ else 0

structure Table where
  A : Label → Label → ℕ
  B : Label → Label → ℕ
  m : Label → Label → TypeKey → ℤ

structure Table.Correct (T : Table) (q : ℕ) (p : Plan) : Prop where
  routes : ∀ i j, i < j → edge q i j = false →
    routedNorm p.a q p i j ≤ 2*T.A i j / 2^30 ∧
    routedNorm p.b q p i j ≤ 2*T.B i j / 2^30
  rows : ∀ i j, i < j → edge q i j = false → ∀ z : TypeKey, z.allowed q i j →
    check (fun k => Rank.gram p.sheet.F k i j) (T.m i j z) z.index (T.A i j) (T.B i j) = true
  floor : ∀ i j, i < j → edge q i j = false → ∀ z : TypeKey, z.allowed q i j →
    p.sheet.pairLo i j + Price.correction p.sheet.prices i j z ≤ (T.m i j z : ℝ) / 2^56

end T22.Price.Chart.Nonedge
