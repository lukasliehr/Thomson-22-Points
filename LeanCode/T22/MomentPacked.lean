import CAP.Core.PackedLemmas
import Mathlib.Data.Nat.ModEq

/-! The loss bound used on the final nine meshes. The i-th 64-bit
slot holds the ceiling of the absolute residual coefficient at scale
2^60. The upper 14 bits must vanish. Reduction modulo 2^64-1 then
sums the slots exactly, as the sum lies strictly below the modulus. -/
namespace T22.Moment
open CAP Finset

structure Packet where
  n : ℕ
  data : ℕ

def Packet.valid (a : Packet) : Bool :=
  Nat.ble a.n (2^13) &&
    Nat.beq (Nat.shiftRight a.data (Nat.mul 64 a.n)) 0 &&
    Nat.beq (Nat.land a.data (Nat.mul (2^64-2^50) (ones 64 a.n))) 0

def Packet.loss (a : Packet) := Nat.mod a.data (mask 64)

theorem mod_step (k : ℕ) : 2^(64*k) ≡ 1 [MOD mask 64] :=
  have e : 2^64 ≡ 1 [MOD mask 64] := by decide +kernel
  by simpa only [pow_mul,one_pow] using e.pow k

theorem reduce_sum (f : ℕ → ℕ) : ∀ n, packSum 64 n f ≡ ∑ i ∈ range n, f i [MOD mask 64]
  | 0 => by simp [Nat.ModEq]
  | n+1 =>
    have h := (reduce_sum f n).add ((mod_step n).mul_left (f n))
    by simpa only [packSum,sum_range_succ,mul_one] using h

theorem Packet.correct (a : Packet) (ok : a.valid = true) :
    a.loss = ∑ i ∈ range a.n, slot 64 a.data i :=
  let ⟨b,z⟩ := Bool.and_eq_true _ _ |>.mp ok
  let ⟨small,limited⟩ := Bool.and_eq_true _ _ |>.mp b
  have ns : a.n ≤ 2^13 := Nat.ble_eq.mp small
  have width : a.data < 2^(64*a.n) :=
    lt_of_shiftRight_eq_zero (Nat.beq_eq.mp limited)
  have hp := packSum_slot 64 a.n a.data width
  have hi := slots_lt_of_and_hi 64 50 a.n (slot 64 a.data) (by decide)
    (fun i _ => slot_lt 64 a.data i)
    (by rw [hp, ← ones_eq 64 a.n (by decide)]; exact Nat.beq_eq.mp z)
  have bound : (∑ i ∈ range a.n, slot 64 a.data i) ≤ a.n * 2^50 :=
    calc
      _ ≤ ∑ _i ∈ range a.n, (2:ℕ)^50 := sum_le_sum fun i h => (hi i (mem_range.mp h)).le
      _ = _ := by simp
  have low := bound.trans_lt ((Nat.mul_le_mul_right (2^50) ns).trans_lt
    (by decide +kernel : (2:ℕ)^13 * 2^50 < mask 64))
  have sum := (reduce_sum (slot 64 a.data) a.n)
  show a.data % (mask 64) = _ from
    (congrArg (· % (mask 64)) hp.symm).trans (Eq.trans sum (Nat.mod_eq_of_lt low))


structure Receipt where
  center : ℕ
  parts : List Packet

def Receipt.debit (r : Receipt) : ℕ := (r.parts.map Packet.loss).sum

def Receipt.accept (r : Receipt) : Bool :=
  r.parts.all Packet.valid &&
    Nat.blt (Nat.add (Nat.mul 18528753615 (2^60)) (Nat.mul 100000000 r.debit))
      (Nat.mul 100000000 r.center)

end T22.Moment
