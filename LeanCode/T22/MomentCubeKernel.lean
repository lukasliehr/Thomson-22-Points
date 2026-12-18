import T22.MomentCubeData
import T22.LocalStrongGroup

/-! Per-surface work. Three directed transfers, three angle prices
and seven zonal coefficients for each side. All forty faces of a leaf
can reuse the same seven packed Gram matrices. -/
noncomputable section
namespace T22.Moment.Cube
open Strong CAP Rank Rank.Labels CAP.Bernstein Packed.Fast

def plus7 (f : Fin 7 → Tile) : Tile :=
  (f 0).add ((f 1).add ((f 2).add ((f 3).add ((f 4).add ((f 5).add (f 6))))))

def flip (q : ℕ) (i j k : Label) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun t s =>
    if face q i j (vertex t) then
      s + if t < k.val then 1 else if k.val < t then -1 else 0
    else s) 22

def liftInt (n b : ℕ) : ℤ := (n:ℤ) - b

def share (L : Leaf) (i j : Label) (p : ℕ) : ℤ :=
  liftInt (slot 32 L.shares (3*index i j+p)) 2147483648

def priceA (L : Leaf) (k : Label) := liftInt (unpackL L k) 2147483648

def credit (L : Leaf) (i j : Label) := liftInt (unpackC L i j) 2361183241434822606848

def gram (g : Fin 7 → ℕ) (i j : Label) (k : Fin 7) :=
  liftInt (slot 40 (g k) (i.val + 23*j.val)) 34359738368

def harmonic (g : Fin 7 → ℕ) (a : Fin 3) (i j : Label) :=
  plus7 fun k => (bank a (k.val+2)).zsmul (-(gram g i j k)*2^27)

def transfers (a : Fin 3) (B : ℕ → ℤ) : Tile :=
  ((bank a 9).zsmul (B 0)).add (((bank a 10).zsmul (B 1)).add ((bank a 11).zsmul (B 2)))

def correction (C p : ℤ) : ℤ :=
  -(C * N + 32 * (M:ℤ) + p.natAbs * (2^47*5^8))

def side (L : Leaf) (q : ℕ) (g : Fin 7 → ℕ) (a : Fin 3) (i j k : Label) : Tile :=
  let p := priceA L k
  let b := min i j
  let c := max i j
  let s := flip q i j k
  ((bank a 0).zsmul (p*5^14)).add (
    ((bank a 1).nsmul (2^29*5^14)).add (
      (harmonic g a b c).add (
        (transfers a (share L b c)).zsmul (s*M) |>.add (unit.zsmul (correction (credit L b c) p)))))

def root (L : Leaf) (q : ℕ) (g : Fin 7 → ℕ) (i j k : Label) :=
  (side L q g 0 i j k).add ((side L q g 2 j k i).add (side L q g 1 k i j))

def check (L : Leaf) (q : ℕ) (i j k : Label) (t : CAP.Bernstein.Tree) :=
  (root L q (angular.G L.factors) i j k).test t

end T22.Moment.Cube
