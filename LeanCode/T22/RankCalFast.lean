import T22.RankCalTable


noncomputable section
namespace T22.Price.Cal.Coeff
open T22.Price.Cal.Core 
open T22.Price.Lanes (Box left right cut lo hi every idx Order)
open CAP.Enum CAP
set_option maxHeartbeats 3200000


/-- Kronecker evaluation of each of the twenty homogeneous coefficients at once. -/
def packedMon (a b i : Nat) :=
  Nat.mul (Nat.pow (Nat.add a (Nat.shiftLeft b 768)) i) (Nat.pow (Nat.succ (Nat.shiftLeft 1 768)) (Nat.sub 19 i))

def digit (a b i j : Nat) := slot 768 (packedMon a b i) j
def gridN : ℕ := 32000000000

def dn (a b j : ℕ) : ℕ := (1024 * gridN^18) * digit a b 1 j
def posF (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => (1024 * gridN^19) * f 0
  | 1 => (1024 * gridN^16) * f 3
  | 2 => (3072 * gridN^16) * f 3
  | 3 => (6144 * gridN^16) * f 3 + (640 * gridN^12) * f 7
  | 4 => (10240 * gridN^16) * f 3 + (4480 * gridN^12) * f 7
  | 5 => (15360 * gridN^16) * f 3 + (17920 * gridN^12) * f 7 + (504 * gridN^8) * f 11
  | 6 => (21504 * gridN^16) * f 3 + (53760 * gridN^12) * f 7 + (5544 * gridN^8) * f 11
  | 7 => (28672 * gridN^16) * f 3 + (134400 * gridN^12) * f 7 + (33264 * gridN^8) * f 11 + (429 * gridN^4) * f 15
  | _ => 0
def negF (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => (2048 * gridN^18) * f 1
  | 2 => (2048 * gridN^18) * f 1 + (768 * gridN^14) * f 5
  | 3 => (2048 * gridN^18) * f 1 + (3840 * gridN^14) * f 5
  | 4 => (2048 * gridN^18) * f 1 + (11520 * gridN^14) * f 5 + (560 * gridN^10) * f 9
  | 5 => (2048 * gridN^18) * f 1 + (26880 * gridN^14) * f 5 + (5040 * gridN^10) * f 9
  | 6 => (2048 * gridN^18) * f 1 + (53760 * gridN^14) * f 5 + (25200 * gridN^10) * f 9 + (462 * gridN^6) * f 13
  | 7 => (2048 * gridN^18) * f 1 + (96768 * gridN^14) * f 5 + (92400 * gridN^10) * f 9 + (6006 * gridN^6) * f 13
  | _ => 0

def digits (a b j : ℕ) := fun k => digit a b k j

def pos (a b j : ℕ) := posF (digits a b j)
def neg (a b j : ℕ) := negF (digits a b j)

def left' (b : Box) (s : ℕ) := 32 * b.lo.toNat + s * (b.hi.toNat - b.lo.toNat)
def test (b : Box) (s j : ℕ) :=
  let a := left' b s
  let c := left' b (s+1)
  let d := dn a c j
  let v := 20*s+j
  let base := slot 64 b.q v
  let shift := d <<< 28
  Nat.blt 0 d && Nat.ble (base*d) ((pos a c j 0 <<< 26) + shift) &&
    allBelow (fun i =>
      let hi := (pos a c j (i+1) <<< 26) + shift
      let lo := (neg a c j (i+1) <<< 26) + slot 64 (b.p (idx i)) v * d
      Nat.ble lo hi && Nat.ble hi (lo+d)) 7

def verify' (b : Box) := allBelow (fun s => allBelow (test b s) 20) 32


end T22.Price.Cal.Coeff
