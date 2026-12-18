import T22.SplitBill
import CAP.Core.PackedLemmas
import CAP.Core.Force

/-! Widen the 484 adjacency positions into ten-bit lanes. Adapted from T17.MapPriceWiden. -/
namespace T22.Split.Lanes
open CAP T22.Rank.Labels
noncomputable section
set_option exponentiation.threshold 5000

def spread (k x : ℕ) :=
  frcN x fun s =>
    Nat.land (Nat.lor s (Nat.shiftLeft s (Nat.mul 9 k)))
      (Nat.mul (mask (Nat.mul 1 k)) (ones (Nat.mul 10 k) (Nat.div (Nat.add 483 k) k)))

def widen (n : ℕ) :=
  spread 1 (spread 2 (spread 4 (spread 8 (spread 16 (spread 32
    (spread 64 (spread 128 (spread 256 n))))))))



theorem fromSlot (w j b X : ℕ) (hb : b < w) :
    (slot w X j).testBit b = X.testBit (w*j+b) := by
  rw [slot_eq, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  simp only [hb,decide_true,Bool.true_and]

theorem laneMask (w k m j b : ℕ) (hw : k < w) (hj : j < m) (hb : b < w) :
    (mask k * ones w m).testBit (w*j+b) = decide (b < k) :=
  have e : mask k * ones w m = packSum w m (fun _ => mask k) :=
    (congrArg (mask k * ·) (ones_eq w _ (Nat.zero_lt_of_lt hw))).trans
      (packSum_const _ _ _).symm
  have ck : mask k < 2^w :=
    (mask_eq k).trans_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hw))
  by
    rw [← fromSlot w j b _ hb, e, slot_packSum _ _ _ (fun _ _ => ck) _ hj,
        mask_eq, Nat.testBit_two_pow_sub_one]

def Space (k src X : ℕ) : Prop :=
  ∀ j b, k*j < 484 → b < 10*k →
    X.testBit (10*k*j+b) = (decide (b < 1*k) && src.testBit (1*k*j+b))

theorem first {x : ℕ} (h : x < 2^484) : Space 512 x x :=
  fun j b hj hb =>
    have hz : j = 0 := by omega
    by
      simp only [hz, Nat.mul_zero, Nat.zero_add]
      exact if e : b < 1*512 then by simp [e] else by
        simp [e, Nat.testBit_lt_two_pow (h.trans_le
          (Nat.pow_le_pow_right (by decide) (show 484 ≤ b by omega)))]

theorem spread_bit {k j b : ℕ} (hk : 0 < k) (hj : k*j < 484) (hb : b < 10*k) (X : ℕ) :
    (spread k X).testBit (10*k*j+b) =
      (((X.testBit (10*k*j+b)) ||
        (decide (10*k*j+b ≥ 9*k) && X.testBit (10*k*j+b-9*k))) && decide (b < 1*k)) :=
  have hidx : j < (483+k)/k := by
    rw [Nat.lt_div_iff_mul_lt hk]
    rw [Nat.mul_comm j k]
    omega
  have s : spread k X = (X ||| X <<< (9*k)) &&& (mask (1*k) * ones (10*k) ((483+k)/k)) :=
    (show frcN X (fun r => (r ||| r <<< (9*k)) &&& (mask (1*k) *
        ones (10*k) ((483+k)/k))) = _ from rfl)
  by rw [s,Nat.testBit_and, Nat.testBit_or,Nat.testBit_shiftLeft,laneMask _ _ _ _ _ (by omega) hidx hb]


theorem spread_even {k i b src X : ℕ} (hk : 0 < k) (hi : k*(2*i) < 484)
    (hb : b < 1*k) (h : Space (2*k) src X) :
    (spread k X).testBit (10*k*(2*i)+b) = src.testBit (1*k*(2*i)+b) :=
  have hz : (2*k)*i < 484 := (show 2*k*i = k*(2*i) by ring).trans_lt hi
  have he : X.testBit (10*k*(2*i)+b) = src.testBit (1*k*(2*i)+b) := by
    simpa only [show 10*(2*k)*i = 10*k*(2*i) by ring,show 1*(2*k)*i = 1*k*(2*i) by ring,
      show b < 1*(2*k) by omega,decide_true, Bool.true_and] using h i b hz (by omega)
  have h0 : (decide (10*k*(2*i)+b ≥ 9*k) &&
      X.testBit (10*k*(2*i)+b-9*k)) = false := by
    cases i with
    | zero => simp [show ¬ (b ≥ 9*k) by omega]
    | succ j =>
      have eq : 10*k*(2*(j+1))+b-9*k = 10*(2*k)*j+(11*k+b) :=
        Nat.sub_eq_of_eq_add (by ring)
      have hj : 2*k*j < 484 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ j)) hz
      rw [eq,h _ _ hj (by omega)]
      simp [show ¬(11*k+b < 2*k) by omega]
  by rw [spread_bit hk hi (by omega),he,h0,decide_eq_true hb,Bool.or_false,Bool.and_true]

theorem spread_odd {k i b src X : ℕ} (hk : 0 < k) (hi : k*(2*i+1) < 484)
    (hb : b < 1*k) (h : Space (2*k) src X) :
    (spread k X).testBit (10*k*(2*i+1)+b) = src.testBit (1*k*(2*i+1)+b) :=
  have hz : 2*k*i < 484 :=
    lt_of_le_of_lt (by rw [show 2*k*i=k*(2*i) by ring]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)) hi
  have eg : 10*k*(2*i+1)+b = 10*(2*k)*i+(1*k+b) + 9*k := by ring
  have en : X.testBit (10*k*(2*i+1)+b) = false := by
    rw [show 10*k*(2*i+1)+b = 10*(2*k)*i+(10*k+b) by ring, h i _ hz (by omega)]
    simp [show ¬(10*k+b < 2*k) by omega]
  have er : X.testBit (10*k*(2*i+1)+b-9*k) = src.testBit (1*k*(2*i+1)+b) := by
    rw [Nat.sub_eq_of_eq_add eg, h i _ hz (by omega)]
    simp only [show 1*k+b < 1*(2*k) by omega, decide_true, Bool.true_and,
      show 1*(2*k)*i+(1*k+b) = 1*k*(2*i+1)+b by ring]
  by rw [spread_bit hk hi (by omega),en,er, decide_eq_true hb,
    decide_eq_true (show 10*k*(2*i+1)+b ≥ 9*k by omega),
    Bool.true_and,Bool.false_or,Bool.and_true]


theorem advance {k x w : ℕ} (hk : 0 < k) (h : Space (2*k) x w) :
    Space k x (spread k w) :=
  fun j b hj hb =>
    if he : b < 1*k then by
      simp only [he,decide_true,Bool.true_and]
      exact (show j = 2*(j/2) ∨ j = 2*(j/2)+1 from by omega).elim
        (fun e => by rw [e]; exact spread_even hk (by rw [← e]; exact hj) he h)
        (fun e => by rw [e]; exact spread_odd hk (by rw [← e]; exact hj) he h)
    else by simp [spread_bit hk hj hb,show ¬ b < k by omega]

theorem spread_all {x : ℕ} (h : x < 2^484) : Space 1 x (widen x) :=
  advance (by decide) (advance (by decide) (advance (by decide)
    (advance (by decide) (advance (by decide) (advance (by decide)
    (advance (by decide) (advance (by decide) (advance (by decide) (first h)))))))))

theorem slot_wide {x : ℕ} (h : x < 2^484) {j : ℕ} (hj : j < 484) :
    slot 10 (widen x) j = slot 1 x j :=
  Nat.eq_of_testBit_eq fun b =>
    if hb : b < 10 then by
      rw [fromSlot _ _ _ _ hb]
      have hbit : (widen x).testBit (10*j+b) = (decide (b < 1) && x.testBit (1*j+b)) := by
        simpa only [mul_one] using (spread_all h j b (by omega) hb)
      exact if hb' : b < 1 then by simp [hbit,hb',fromSlot _ _ _ _ hb']
        else by simp [hbit,hb',Nat.testBit_lt_two_pow
          ((slot_lt 1 x j).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hb')))]
    else by rw [Nat.testBit_lt_two_pow ((slot_lt 10 _ _).trans_le
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt hb))), Nat.testBit_lt_two_pow
      ((slot_lt 1 _ _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]


theorem final_size (x : ℕ) : spread 1 x < 2^(10*484) :=
  have w : mask 1 < 2^10 := by rw [mask_eq]; decide
  have e : mask 1 * ones 10 484 = packSum 10 484 (fun _ => mask 1) := by
    rw [ones_eq _ _ (by decide),packSum_const 10 484 (mask 1)]
  have lim := e.trans_lt (packSum_lt _ _ _ (fun _ _ => w))
  have h : spread 1 x = (x ||| x <<< 9) &&& (mask 1 * ones 10 484) := rfl
  h.trans_lt (Nat.and_le_right.trans_lt lim)



def bytes (M : ℕ) := widen (slot 484 M 0)

theorem bytes_lt (M : ℕ) : bytes M < 2^(10*484) :=
  final_size (spread 2 (spread 4 (spread 8 (spread 16 (spread 32
    (spread 64 (spread 128 (spread 256 (slot 484 M 0)))))))))

theorem byte_eq (M : ℕ) {k : ℕ} (hk : k < 484) :
    slot 10 (bytes M) k = (M.testBit k).toNat :=
  have he := slot_wide (slot_lt 484 M 0) hk
  have hbit := fromSlot 484 0 k M hk
  have e : slot 1 (slot 484 M 0) k = (M.testBit k).toNat := by
    have hu : (slot 484 M 0).testBit k = M.testBit k := by simpa using hbit
    rw [← hu,Nat.testBit_eq_decide_div_mod_eq,slot_eq,one_mul,pow_one]
    have hq := Nat.mod_lt (slot 484 M 0 / 2^k) (by decide : 0 < 2)
    rcases (by omega : slot 484 M 0 / 2^k % 2 = 0 ∨ slot 484 M 0 / 2^k % 2 = 1)
      with h|h <;> rw [h] <;> rfl
  he.trans e

end
end T22.Split.Lanes
#print axioms T22.Split.Lanes.byte_eq
