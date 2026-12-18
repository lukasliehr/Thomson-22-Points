import T22.FullData
import T22.RankCounts

/-! A local certificate for the degree filter. The witness is either a
single high degree, a sorted list of five extreme vertices, or an
index into a surviving stream. Every surviving code must agree exactly. -/
noncomputable section
namespace T22.Census.Filter
open Rank Rank.Labels CAP.Enum

def small (w i : Nat) := vertex (Nat.land 31 (Nat.shiftRight w (Nat.mul 5 i)))
def extremes (g tag : Nat) (i : Nat) : Bool :=
  let x := small tag i
  let d := degree g x
  (Nat.beq d 4 || Nat.beq d 7) &&
    (Nat.beq i 4 || Nat.blt x.val (small tag (i+1)).val)

def test (g t : Nat) : Bool :=
  if Nat.blt t 22 then Nat.blt 7 (degree g (vertex t))
  else if Nat.ble (2^29) t then allBelow (extremes g t) 5
  else if Nat.beq t 22 then Nat.beq g (split.row 63626)
  else Nat.blt (t-23) fullIn.size && Nat.beq g (fullIn.row (t-23))

def tagAt (tags : List Nat) (i : Nat) : Nat :=
  Nat.land (Nat.shiftRight (tags.getD (i/512) 0) (32*(i%512))) 4294967295

def scan (i n : Nat) := allBelow (fun k => test (split.row (i+k)) (tagAt marks (i+k))) n

theorem sub {i n k : Nat} (h : scan i n = true) (hk : i ≤ k) (hb : k < i+n) :
    test (split.row k) (tagAt marks k) = true :=
  have hb' : k-i < n := by omega
  have h' := (allBelow_iff _ _).mp h (k-i) hb'
  by simpa only [Nat.add_sub_of_le hk] using h'

theorem join {i n k : Nat} (h : scan i n = true) (h' : scan (i+n) k = true) :
    scan i (n+k) = true :=
  (allBelow_iff _ _).mpr fun j e =>
    if a : j < n then sub h (Nat.le_add_right i j) (Nat.add_lt_add_left a i)
    else sub h' (by omega) (by omega)


end T22.Census.Filter
