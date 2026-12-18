import T22.DirectQuick

/-! Reverse all twenty-two signed columns in one sequence of twenty-one
mask operations. This works for the non-power-of-two length 21. -/
noncomputable section
namespace T22.Rank.Direct.Reverse
open Fast CAP CAP.PSD Finset
set_option exponentiation.threshold 20000

def reflect (x : ℕ) :=
  addUp (fun j => Nat.shiftLeft (flip (u x j)) (Nat.mul Row.stride j)) 22
def take (x i : ℕ) :=
  Nat.land (Nat.shiftRight x (Nat.mul w i)) Row.headMask
def reverse (x : ℕ) :=
  addUp (fun i => Nat.shiftLeft (take x (20-i)) (Nat.mul w i)) 21
def mirror (x k : ℕ) := u (reverse (reflect x)) k

def spread (x k : ℕ) :=
  let y := flip (u x k)
  let full := Nat.mul 3556769792 (ones Row.stride 22)
  let neg := Nat.mul 8192 (Nat.add (Row.grasp (Nat.mul x (ones w 21)))
      (Nat.mul (dotP w 21 y (ones w 21)) (ones Row.stride 22)))
  Nat.sub (Nat.add (Row.grasp (Nat.mul x (mirror x k))) full) neg

theorem reflect_eq (x : ℕ) : reflect x =
    packSum Row.stride 22 (fun j => flip (u x j)) := by
  rw [reflect, addUp_eq, Fin.sum_univ_eq_sum_range
     (fun i => Nat.shiftLeft (flip (u x i)) (Nat.mul Row.stride i))]
  simp only [packSum, show ∀ x k, Nat.shiftLeft x k = x * 2^k from Nat.shiftLeft_eq, Nat.mul_eq]

theorem reflect_row {x : ℕ} (hv : valid x = true) {k : ℕ} (hk : k < 22) :
    u (reflect x) k = flip (u x k) := by
  rw [u, reflect_eq]
  exact slot_packSum Row.stride 22 _ (fun j hj => (good_flip (row_ok hv hj)).1) _ hk

theorem take_low (x i j : ℕ) :
    slot Row.stride (x >>> (w*i)) j &&& mask w = slot w x (21*j+i) := by
  rw [slot_eq,mask_eq,Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _
    (pow_dvd_pow (2 : ℕ) Row.narrow), slot_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    ← pow_add]
  rw [show w*i + Row.stride*j = w*(21*j+i) by unfold Row.stride w; ring]

theorem take_eq (x i : ℕ) (hi : i < 21) :
    take x i = packSum Row.stride 22 (fun j => slot w (u x j) i) :=
  have ht : take x i < 2^(Row.stride*22) := Nat.and_le_right.trans_lt Row.head_lt
  (packSum_slot Row.stride 22 (take x i) ht).symm.trans
    (packSum_congr Row.stride 22 fun j hj => by
      change slot Row.stride ((x >>> (w*i)) &&& Row.headMask) j = _
      rw [Row.slot_and, Row.slot_head j hj, take_low, Row.row_slot _ _ _ hi])

theorem reverse_eq (x : ℕ) :
    reverse x = packSum Row.stride 22 (fun j => revP w (u x j) 21) := by
  rw [reverse, addUp_eq, Fin.sum_univ_eq_sum_range
     (fun i => Nat.shiftLeft (take x (20-i)) (Nat.mul w i))]
  calc
    _ = ∑ i ∈ range 21, 2^(w*i)*packSum Row.stride 22 (fun j => slot w (u x j) (20-i)) :=
      sum_congr rfl fun i _ => by
        rw [take_eq _ _ (by omega), show ∀ n k, Nat.shiftLeft n k = n * 2^k from Nat.shiftLeft_eq,
          Nat.mul_eq, mul_comm]
    _ = _ := by
      simp only [revP_eq, packSum, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem mirror_eq {x : ℕ} (hv : valid x = true) {k : ℕ} (hk : k < 22) :
    mirror x k = revP w (flip (u x k)) 21 :=
  have hs (j : ℕ) (_ : j < 22) :
      revP w (u (reflect x) j) 21 < 2^Row.stride := by
    rw [revP_eq]
    exact packSum_lt w 21 _ (fun i _ => slot_lt _ _ _)
  by rw [mirror, reverse_eq, show ∀ a j, u a j = slot Row.stride a j from fun _ _ => rfl,
        slot_packSum _ _ _ hs k hk, reflect_row hv hk]

theorem spread_eq {x : ℕ} (hv : valid x = true) {k : ℕ} (hk : k < 22) :
    spread x k = Row.spread x k := by
  simp only [spread,Row.spread,mirror_eq hv hk]

end T22.Rank.Direct.Reverse
