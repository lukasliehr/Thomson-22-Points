import T22.ParamTensorBase

/-! Each mean takes the floor independently in all 216 lanes. Cutting
off the low bits before shifting prevents overflow across lane boundaries.
The low bit of the conjunction recovers the carry for two odd inputs. -/
noncomputable section
namespace T22.Price.Chart.Tri.Cut
open CAP
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 16000

theorem land_slot (x y i : ℕ) :
    slot 64 (Nat.land x y) i = slot 64 x i &&& slot 64 y i := by
  simp only [slot,Nat.land_eq,Nat.shiftRight_eq,Nat.shiftRight_and_distrib,Nat.and_assoc]
  rw [← Nat.and_assoc (mask 64),Nat.and_comm (mask 64),Nat.and_assoc,Nat.and_self]

theorem lor_slot (x y i : ℕ) :
    slot 64 (Nat.lor x y) i = slot 64 x i ||| slot 64 y i := by
  simp only [slot,Nat.lor_eq,Nat.land_eq,Nat.shiftRight_eq,Nat.shiftRight_or_distrib,
    Nat.and_or_distrib_right]

theorem period {a : ℕ} (ha : a < 2^64) :
    a * ones 64 216 < 2^(64 * 216) ∧
    ∀ i < 216, slot 64 (a * ones 64 216) i = a := by
  rw [ones_eq _ _ (by decide), ← packSum_const]
  exact ⟨packSum_lt _ _ _ (fun _ _ => ha),fun i hi =>
    slot_packSum _ _ _ (fun _ _ => ha) _ hi⟩

theorem red_slot (x i : ℕ) (hi : i < 216) :
    slot 64 (halves x) i = slot 64 x i / 2 := by
  rw [halves,land_slot,Nat.mul_eq,(period (by decide : 9223372036854775807 < 2^64)).2 i hi]
  simp only [slot,Nat.shiftRight_eq,Nat.land_eq,← Nat.shiftRight_add]
  rw [add_comm 1, Nat.shiftRight_add, Nat.and_assoc,show (mask 64 &&& 9223372036854775807) =
    mask 64 >>> 1 by decide +kernel, ← Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow]

theorem and_odd (x y : ℕ) : ((x &&& y) &&& 1) = (x%2)*(y%2) := by
  have h : ((x &&& y) &&& 1) = (x &&& 1) &&& (y &&& 1) := by
    simp only [Nat.and_assoc]
    rw [← Nat.and_assoc 1,Nat.and_comm 1,Nat.and_assoc,Nat.and_self]
  rw [h,Nat.and_one_is_mod,Nat.and_one_is_mod]
  rcases (by omega : x%2 = 0 ∨ x%2 = 1) with hx|hx <;>
    rcases (by omega : y%2 = 0 ∨ y%2 = 1) with hy|hy <;> rw [hx,hy] <;> decide

theorem avg_nat (x y : ℕ) :
    x/2 + y/2 + (x%2)*(y%2) = (x+y)/2 := by
  rcases (by omega : x%2 = 0 ∨ x%2 = 1) with h|h <;> rw [h] <;> omega

theorem mean_slot (x y i : ℕ) (hi : i < 216) :
    slot 64 (mean x y) i = (slot 64 x i + slot 64 y i) / 2 := by
  let z := Nat.land (Nat.land x y) (ones 64 216)
  have hn := period (by decide : 1 < 2^64)
  rw [one_mul] at hn
  have hy' := (period (by decide : 9223372036854775807 < 2^64)).1
  have h₁ : halves x < 2^(64 * 216) := Nat.and_le_right.trans_lt hy'
  have h₂ : halves y < 2^(64 * 216) := Nat.and_le_right.trans_lt hy'
  have h₃ : z < 2^(64 * 216) := Nat.and_le_right.trans_lt hn.1
  have hs (j : ℕ) (hj : j < 216) :
      slot 64 (halves x) j + slot 64 (halves y) j + slot 64 z j =
      (slot 64 x j + slot 64 y j) / 2 := by
    rw [red_slot _ _ hj,red_slot _ _ hj,show z = Nat.land (Nat.land x y) (ones 64 216) from rfl,land_slot,land_slot,hn.2 _ hj,and_odd,avg_nat]
  change slot 64 (halves x + halves y + z) i = _
  rw [← packSum_slot _ _ _ h₁,← packSum_slot _ _ _ h₂,← packSum_slot _ _ _ h₃,
    ← packSum_add, ← packSum_add,slot_packSum _ _ _ _ i hi]
  · exact hs i hi
  · intro j hj
    rw [hs j hj]
    have h := slot_lt 64 x j
    have g := slot_lt 64 y j
    omega

theorem step_slot (s x i : ℕ) (hi : i < 216) :
    slot 64 (step s x) i = (slot 64 x i + slot 64 x (i+s)) / 2 := by
  rw [step,mean_slot _ _ _ hi,Nat.shiftRight_eq,Nat.shiftRight_eq_div_pow,Nat.mul_eq,slot_div,add_comm s]

theorem high_sound {x : ℕ} (h : high x = true) : Nonneg (ofWord x) := by
  have e : Nat.land x signBits = signBits := Nat.eq_of_beq_eq_true h
  have hmask : signBits = 2^63 * ones 64 216 := by decide +kernel
  apply by_coeff
  intro a b c
  let i := 36*a.val+6*b.val+c.val
  have hi : i < 216 := by unfold i; omega
  have he := congrArg (fun t => slot 64 t i) e
  change slot 64 (Nat.land x signBits) i = slot 64 signBits i at he
  rw [land_slot,hmask,(period (by decide : 2^63 < (2:ℕ)^64)).2 i hi] at he
  have hu : 2^63 ≤ slot 64 x i := he.symm.le.trans Nat.and_le_left
  change 0 ≤ (slot 64 x i:ℤ) - 2^63
  exact sub_nonneg.mpr (by exact_mod_cast hu)

end T22.Price.Chart.Tri.Cut
