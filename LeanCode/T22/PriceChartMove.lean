import T22.PriceChartSpeed
import T22.ParamTensorStripe
import CAP.Core.PackedLinSound

/-! A binary shift at a marked group moves an entire 64-bit value
without looking at its contents. This is a word version of the
small-link coordinate copy used in the 16-point graph verification. -/
noncomputable section
namespace T22.Price.Chart.Batch.Tile
open CAP Finset
open Tri.Cut (lor_slot land_slot whole_slot slide)
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

structure Step where
  a : ℕ
  b : ℕ
  d : ℕ
  left : Bool

def Step.move (s : Step) (x : ℕ) :=
  let high := Nat.land x s.b
  Nat.lor (Nat.land x s.a) (if s.left then Nat.shiftLeft high (64*s.d)
    else Nat.shiftRight high (64*s.d))

def Step.source (s : Step) (j : ℕ) := if s.left then j-s.d else j+s.d

def Step.wire (s : Step) (i j : ℕ) : Bool :=
  let t := s.source j
  (Nat.beq (slot 64 s.a j) (mask 64) && Nat.beq (slot 64 s.b t) 0 && Nat.beq i j) ||
  (Nat.beq (slot 64 s.a j) 0 && (!s.left || Nat.ble s.d j) &&
    Nat.beq (slot 64 s.b t) (mask 64) && Nat.beq i t)

theorem shift_line (x j d : ℕ) (left : Bool) :
    slot 64 (if left then Nat.shiftLeft x (64*d) else Nat.shiftRight x (64*d)) j =
    if !left || Nat.ble d j then slot 64 x (if left then j-d else j+d) else 0 := by
  cases left
  · simp only [Bool.false_eq_true,if_false,Bool.not_false,Bool.true_or,if_true,
      Nat.shiftRight_eq,Nat.shiftRight_eq_div_pow,slot_div]
    rw [add_comm]
  simp only [if_true,Bool.not_true,Bool.false_or,Nat.shiftLeft_eq',Nat.ble_eq]
  split
  next h => exact (congrArg (slot 64 (x <<< (64*d))) (Nat.sub_add_cancel h).symm).trans (slide x (j-d) d)
  next h =>
    have hd : 64*d = 64*j + (64*(d-j)) := by omega
    have hmod : 2^64 ∣ 2^(64*(d-j)) := pow_dvd_pow _ (by omega)
    rw [slot_eq,Nat.shiftLeft_eq,hd,pow_add,←mul_assoc,mul_right_comm,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hmod _)

theorem Step.copy {s : Step} {i j : ℕ} (h : s.wire i j = true) (x : ℕ) :
    slot 64 (s.move x) j = slot 64 x i := by
  simp only [wire,source,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at h
  simp only [move,lor_slot,land_slot,shift_line]
  rcases h with ⟨⟨a,b⟩,rfl⟩ | ⟨⟨⟨a,r⟩,b⟩,e⟩
  · simp only [a,b,whole_slot,Nat.and_zero,ite_self,Nat.or_zero]
  · have er : (!s.left || Nat.ble s.d j) = true := by simpa only [Bool.or_eq_true] using r
    simp only [a,b,e,er,whole_slot,Nat.and_zero,Nat.zero_or,if_true]

def keep (w : Bool) (a : Axis) :=
  Nat.mul (mask 64) (ones (Nat.mul 64 (stride w a)) (width w a))

theorem trim (n h x : ℕ) (hh : 0 < h) :
    Nat.land x (Nat.mul (mask 64) (ones (Nat.mul 64 h) n)) =
    packSum (64*h) n (fun i => slot 64 x (h*i)) := by
  have hm : mask 64 < 2^(64*h) :=
    by rw [CAP.mask_eq]; exact (Nat.sub_lt (by decide : 0 < 2^64) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let N := 2^(64*h*n)
  let y := packSum (64*h) n fun _ => mask 64
  have hy : y < N := packSum_lt _ _ _ fun _ _ => hm
  have hx : x%N < N := Nat.mod_lt _ (Nat.two_pow_pos _)
  have ht : x &&& y = (x%N) &&& y :=
    calc
      _ = (x &&& y)%N := (Nat.mod_eq_of_lt (Nat.and_le_right.trans_lt hy)).symm
      _ = _ := by rw [Nat.and_mod_two_pow,Nat.mod_eq_of_lt hy]
  simp only [Nat.land_eq,Nat.mul_eq,ones_eq _ _ (show 0 < 64*h by omega),← packSum_const]
  rw [ht, ←packSum_slot _ _ _ hx]
  unfold y
  rw [packSum_and _ _ _ _ (fun _ _ => slot_lt _ _ _) (fun _ _ => hm)]
  apply packSum_congr
  intro i hi
  have e : slot 64 (slot (64*h) x i) 0 = slot 64 x (h*i) := by rw [slot_row 64 h x i 0 hh,add_zero,mul_comm i h]
  rw [slot_mod _ _ _ _ hi, ← e]
  simp only [slot,Nat.mul_eq,Nat.mul_zero,Nat.shiftRight_eq,Nat.shiftRight_zero,Nat.land_eq,Nat.and_comm]

end T22.Price.Chart.Batch.Tile
