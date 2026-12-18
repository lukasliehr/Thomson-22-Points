import T22.PriceChartSigns
import T22.ParamAffineData

/-! Broadcast one-dimensional data to all 512 or 864 boxes using
the three stride masks of the actual tensor order. -/
noncomputable section
namespace T22.Price.Chart.Batch
open CAP CAP.Enum Finset
open T22.Price.Chart.Affine (count addr)
open Tri (Index Input)
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option exponentiation.threshold 64000

abbrev Axis := Fin 3

def width (w : Bool) (a : Axis) :=
  if Nat.beq a.val 0 then Fit.count w false else Fit.count false w

def stride (w : Bool) (a : Axis) : ℕ :=
  if Nat.beq a.val 0 then (if w then 144 else 64)
  else if Nat.beq a.val 1 then (if w then 12 else 8)
  else 1

def pos (w : Bool) (a : Axis) (j : ℕ) := (j / stride w a) % width w a

def laneMask (w : Bool) (a : Axis) (i : ℕ) :=
  let h := stride w a
  let l := Nat.mul h (width w a)
  let c := Nat.div (count w) l
  Nat.shiftLeft (Nat.mul (ones 64 h) (ones (Nat.mul 64 l) c)) (Nat.mul 64 (Nat.mul h i))

def test (w : Bool) (a : Axis) :=
  allBelow (fun i => frcN (laneMask w a i) fun x =>
    Nat.blt x (Nat.shiftLeft 1 (Nat.mul 64 (count w))) &&
      allBelow (fun j => Nat.beq (slot 64 x j) (if Nat.beq (pos w a j) i then 1 else 0)) (count w))
    (width w a)

theorem ok (w : Bool) (a : Axis) : test w a = true :=
  by cases w <;> fin_cases a <;> decide +kernel

theorem pos_lt (w : Bool) (a : Axis) (j : ℕ) : pos w a j < width w a :=
  Nat.mod_lt _ (by cases w <;> fin_cases a <;> decide)

theorem bounds {w : Bool} {i j k : ℕ} (hi : i < Fit.count w false)
    (hj : j < Fit.count false w) (hk : k < Fit.count false w) :
    addr w i j k < count w ∧ pos w 0 (addr w i j k) = i ∧ pos w 1 (addr w i j k) = j ∧
    pos w 2 (addr w i j k) = k := by
  cases w <;> norm_num [addr,count,pos,width,stride,Fit.count,Nat.beq_eq] at * <;> omega

def repeatAxis (w : Bool) (a : Axis) (f : ℕ → ℤ) : ℤ :=
  Lanes.reduce (fun i => f i * (laneMask w a i:ℤ)) (width w a)

theorem mask_eq (w : Bool) (a : Axis) (i : ℕ) (hi : i < width w a) :
    (laneMask w a i:ℤ) = seq (count w) (fun j => if pos w a j = i then 1 else 0) :=
  have h := (allBelow_iff _ _).mp (ok w a) i hi
  let ⟨f,g⟩ := Bool.and_eq_true_iff.mp h
  have hb : laneMask w a i < 2^(64*count w) :=
    by simpa only [Nat.shiftLeft_eq',Nat.one_shiftLeft,Nat.mul_eq] using Nat.blt_eq.mp f
  by
    rw [← seq_decode hb]
    apply seq_eq
    intro j hj
    rw [Nat.beq_eq.mp ((allBelow_iff _ _).mp g j hj)]
    simp only [Nat.beq_eq,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

theorem repeat_eq (w : Bool) (a : Axis) (f : ℕ → ℤ) :
    repeatAxis w a f = seq (count w) (fun j => f (pos w a j)) := by
  have he (i : ℕ) (hi : i < width w a) :
      f i * (laneMask w a i:ℤ) =
        seq (count w) (fun j => f i * (if pos w a j = i then 1 else 0)) :=
    by rw [mask_eq w a i hi,seq_mul]
  rw [repeatAxis,Lanes.reduce_spec]
  refine (sum_congr rfl (fun i hi => he i (mem_range.mp hi))).trans ?_
  rw [← seq_sum]
  apply seq_eq
  intro j _
  simp [mul_ite,pos_lt w a j]

end T22.Price.Chart.Batch
