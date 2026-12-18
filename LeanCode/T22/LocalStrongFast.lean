import CAP.Core.Force
import CAP.Core.Packed

/-! Degree-seven packed comparisons. The number of segments is 32 for
the zonal sieve and 64 for the angular boxes. -/
namespace T22.Packed.Fast
open CAP
noncomputable section

def s7 (a b c d e f g : Nat) := Nat.add (Nat.add (Nat.add a b) (Nat.add c d)) (Nat.add (Nat.add e f) g)

def negatives (a b c d e f g : Nat) :=
  s7 (Nat.sub 34359738368 a) (Nat.sub 34359738368 b) (Nat.sub 34359738368 c)
    (Nat.sub 34359738368 d) (Nat.sub 34359738368 e) (Nat.sub 34359738368 f) (Nat.sub 34359738368 g)

def combine (m : Nat) (cols : Nat → Nat) (a b c d e f g : Nat) :=
  let S := ones 64 (m*16)
  let all := s7 a b c d e f g
  let allC := s7 (cols 1) (cols 2) (cols 3) (cols 4) (cols 5) (cols 6) (cols 7)
  let pos := Nat.add
    (Nat.add (Nat.mul 68887059900259106816 S) (Nat.mul 1073741824 (cols 0)))
    (s7 (Nat.mul a (cols 1)) (Nat.mul b (cols 2)) (Nat.mul c (cols 3))
      (Nat.mul d (cols 4)) (Nat.mul e (cols 5)) (Nat.mul f (cols 6)) (Nat.mul g (cols 7)))
  Nat.sub pos (Nat.add (Nat.mul 34359738368 allC) (Nat.mul (Nat.mul 268435456 all) S))

def bad := 5192296858534827628530496329220096

def block (m A lo hi hint neg : Nat) : Nat :=
  let start := Nat.mul lo 16
  let count := Nat.mul (Nat.sub hi lo) 16
  let sliced := Nat.land (Nat.shiftRight A (Nat.mul 64 start)) (mask (Nat.mul 64 count))
  frcN (slot 64 A (Nat.add hint start)) fun x =>
    frcN (ones 64 count) fun S =>
      let flags := Nat.mul 9223372036854775808 S
      let shifted := Nat.add sliced (Nat.mul (Nat.sub 9223372036854775808 x) S)
      if Nat.blt lo hi && Nat.ble hi m && Nat.blt hint count && Nat.blt x 9223372036854775808 &&
          Nat.beq (Nat.land shifted flags) flags
      then Nat.sub (Nat.add x 17179869184) neg else bad

def contribution (m : Nat) (cols : Nat → Nat) (a b c d e f g lo hi hint : Nat) :=
  frcN (negatives a b c d e f g) fun neg =>
    if Nat.blt (Nat.add (s7 a b c d e f g) (Nat.mul 2 neg)) 256624295936
    then frcN (combine m cols a b c d e f g) fun A => block m A lo hi hint neg
    else bad


end
end T22.Packed.Fast
