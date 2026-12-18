import T22.ChartSideKernel
import CAP.Subdivision.BernWeight

namespace T22.Price.Chart.Fit.Side
open CAP Finset
set_option maxRecDepth 9000
set_option exponentiation.threshold 16000
noncomputable section

def addr (a b c : Fin 6) := 36*a.val+6*b.val+c.val

def Plane.digit (p : Plane) (n : ℕ) :=
  p.value (Fin.ofNat 6 (n/36)) (Fin.ofNat 6 (n/6)) (Fin.ofNat 6 n)

theorem digit_addr (p : Plane) (a b c : Fin 6) :
    p.digit (addr a b c) = p.value a b c := by
  have ha : Fin.ofNat 6 (addr a b c / 36) = a := by apply Fin.ext; simp [Fin.ofNat,addr]; omega
  have hb : Fin.ofNat 6 (addr a b c / 6) = b := by apply Fin.ext; simp [Fin.ofNat,addr]; omega
  have hc : Fin.ofNat 6 (addr a b c) = c := by apply Fin.ext; simp [Fin.ofNat,addr]; omega
  rw [Plane.digit,ha,hb,hc]

theorem gather_eq (s : ℕ) (f : Vect) :
    gather s f = ∑ i, f i * 2^(s*i.val) := by
  have sh (a : ℕ) : Nat.shiftLeft a s = a * 2 ^ s := Nat.shiftLeft_eq _ _
  simp only [gather,Nat.add_eq,sh,Fin.sum_univ_succ]
  change _ = f 0*2^(s*0) + (f 1*2^(s*1) + (f 2*2^(s*2) +
    (f 3*2^(s*3) + (f 4*2^(s*4) + (f 5*2^(s*5) + 0)))))
  simp only [pow_mul]
  ring

theorem cube (g : ℕ → ℕ) :
    ∑ j ∈ range 216, g j = ∑ a, ∑ b, ∑ c, g (addr a b c) := by
  have e (a b c : ℕ) : c + 6*(b+6*a) = 36*a+6*b+c := by omega
  simpa only [e,←Fin.sum_univ_eq_sum_range,addr] using CAP.Bernstein.sum_cube 6 g

theorem word_eq (p : Plane) : p.word = packSum 64 216 p.digit := by
  simp only [Plane.word,Nat.mul_eq,gather_eq,packSum,cube,digit_addr]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum _ _ (p.f a * 2^(2304*a.val)),sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [show 64*addr a b c = 2304*a.val+384*b.val+64*c.val by unfold addr; omega,
      pow_add,pow_add]
  unfold Plane.value
  ring

def Fits (p : Plane) := ∀ a b c : Fin 6, p.value a b c < 2^53

def stepHigh (d : Bool) (q : Plane) (raw n : ℕ) :=
  M * slot 64 raw n + bias + (if d then q.digit n else 0)
def stepLow (d : Bool) (p q : Plane) (n : ℕ) :=
  p.digit n + (if d then 0 else q.digit n)

theorem high_eq (d : Bool) (q : Plane) {raw : ℕ} (h : raw < 2^(64*216)) :
    high d q raw = packSum 64 216 (stepHigh d q raw) := by
  have hz : packSum 64 216 (fun _ => 0) = 0 := by simp [packSum]
  unfold high stepHigh
  cases d <;> simp only [Nat.add_eq,Nat.mul_eq,packSum_add,packSum_mul,packSum_const 64 216 bias,J,
    ones_eq _ _ (by decide : 0 < 64),packSum_slot _ _ _ h,Bool.false_eq_true,if_false,if_true,word_eq,hz]

theorem low_eq (d : Bool) (p q : Plane) :
    low d p q = packSum 64 216 (stepLow d p q) := by
  have hz : packSum 64 216 (fun _ => 0) = 0 := by simp [packSum]
  unfold stepLow
  cases d <;> simp only [low,packSum_add,Nat.add_eq,word_eq,
    Bool.false_eq_true,if_false,if_true,hz]

def combine (d : Bool) (x y : ℝ) := if d then x-y else x+y

theorem read {d : Bool} {p q : Plane} {raw : ℕ} (h : raw < 2^(64*216))
    (hp : Fits p) (hq : Fits q) (ok : test d p q raw = true) (a b c : Fin 6) :
    |((slot 64 raw (addr a b c):ℝ)-2^28) -
       combine d (p.value a b c) (q.value a b c) / M| ≤ 5 := by
  simp only [test,Bool.and_eq_true,Nat.beq_eq,J,ones_eq _ _ (by decide : 0 < 64),
    Nat.mul_eq,Nat.sub_eq,high_eq d q h,low_eq] at ok
  have hr : ∀ j, j < 216 → slot 64 raw j < 2^32 :=
    slots_lt_of_and_hi 64 32 216 (slot 64 raw) (by decide) (fun j _ => slot_lt 64 raw j) (by
      rw [packSum_slot _ _ _ h]; exact ok.1)
  have bounds (j : ℕ) (hj : j < 216) :
      stepLow d p q j ≤ stepHigh d q raw j ∧
      stepHigh d q raw j - stepLow d p q j < 2^64 := by
    have pu : p.digit j < 2^53 := hp _ _ _
    have qu : q.digit j < 2^53 := hq _ _ _
    have hu := hr j hj
    unfold stepHigh stepLow bias M
    split <;> omega
  have hv := ok.2
  rw [packSum_sub _ _ _ _ (fun j hj => (bounds j hj).1)] at hv
  have hi : addr a b c < 216 := by unfold addr; omega
  have hb := slots_bounds_of_and_hi 64 27 216 (2^60) (fun j => stepHigh d q raw j - stepLow d p q j) (by decide) (by decide)
    (fun j hj => (bounds j hj).2) hv (addr a b c) hi
  have hl := Nat.cast_le (α:=ℝ) |>.mpr hb.1
  have hu := Nat.cast_lt (α:=ℝ) |>.mpr hb.2
  rw [Nat.cast_sub (bounds _ hi).1] at hl hu
  have eq : bias = 1148894972833955840 := by decide
  rw [stepHigh,stepLow,eq,digit_addr,digit_addr] at hl hu
  cases d <;> norm_num [M,combine] at hl hu ⊢ <;>
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

end
end T22.Price.Chart.Fit.Side
