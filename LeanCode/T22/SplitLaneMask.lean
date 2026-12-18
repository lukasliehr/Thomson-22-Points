import T22.SplitLaneGrid

/-! Count all upper-triangular lanes above a given threshold. -/
noncomputable section
open CAP T22.Split.Layers T22.Rank.Labels T22.Rank Finset
namespace T22.Split.Lanes
set_option exponentiation.threshold 5000

def upper : ℕ := 0x4000000000000000000000000000000000000000000000000000000401000000000000000000000000000000000000000000000000000040100400000000000000000000000000000000000000000000000004010040100000000000000000000000000000000000000000000000401004010040000000000000000000000000000000000000000000040100401004010000000000000000000000000000000000000000004010040100401004000000000000000000000000000000000000000401004010040100401000000000000000000000000000000000000040100401004010040100400000000000000000000000000000000004010040100401004010040100000000000000000000000000000000401004010040100401004010040000000000000000000000000000040100401004010040100401004010000000000000000000000000004010040100401004010040100401004000000000000000000000000401004010040100401004010040100401000000000000000000000040100401004010040100401004010040100400000000000000000004010040100401004010040100401004010040100000000000000000401004010040100401004010040100401004010040000000000000040100401004010040100401004010040100401004010000000000004010040100401004010040100401004010040100401004000000000401004010040100401004010040100401004010040100401000000040100401004010040100401004010040100401004010040100400
theorem upper_small : upper < 2^(10*484) := by decide +kernel

theorem upper_eq : ∀ i j : Vertex, slot 10 upper (addr i j) = if i < j then 1 else 0 :=
  by decide +kernel

def high (z : ℕ) := Nat.land (Nat.shiftRight z 9) upper

theorem shifted (z n : ℕ) :
    (slot 10 (z >>> 9) n &&& 1) = ((slot 10 z n).testBit 9).toNat := by
  rw [Nat.and_one_is_mod,slot_eq,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^10),
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    ← pow_add, add_comm 9, Nat.testBit_eq_decide_div_mod_eq,slot_eq]
  rw [show 2^10=2^9*2 by decide, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have hq := Nat.mod_lt (z / 2^(10*n+9)) (by decide : 0 < 2)
  rw [Nat.div_div_eq_div_mul,←pow_add]
  rcases (by omega : z / 2^(10*n+9) % 2 = 0 ∨ z / 2^(10*n+9) % 2 = 1)
    with h|h <;> rw [h] <;> rfl

theorem masked (z : ℕ) (i j : Vertex) :
    slot 10 (high z) (addr i j) =
      if i < j then ((slot 10 z (addr i j)).testBit 9).toNat else 0 :=
  have e : slot 10 (high z) (addr i j) = slot 10 (z >>> 9) (addr i j) &&&
      slot 10 upper (addr i j) := by
    simp only [high,slot,Nat.land_eq,Nat.shiftRight_eq,Nat.shiftRight_and_distrib,
      Nat.and_assoc]
    rw [← Nat.and_assoc (mask 10), Nat.and_comm (mask 10), Nat.and_assoc, Nat.and_self]
  by
    rw [e,upper_eq]
    split
    · exact shifted _ _
    · simp

theorem byte_hit {n c : ℕ} (hn : n < 450) (hc : c < 450) :
    ((n + (512-c)).testBit 9).toNat = if c ≤ n then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split <;> simp_all <;> omega

def offset (k : ℕ) := Nat.mul (Nat.sub 512 k) (ones 10 484)
def markers (z k : ℕ) := high (Nat.add z (offset k))

theorem markers_eq {f : Vertex → Vertex → ℕ} (h : ∀ i j, f i j < 450) {k : ℕ} (hk : k < 450) :
    markers (plane f) k =
      plane (fun i j => if i < j then (if k ≤ f i j then 1 else 0) else 0) :=
  have du : offset k = plane (fun _ _ => 512-k) := by
    rw [offset,plane,Nat.mul_eq,Nat.sub_eq,ones_eq _ _ (by decide),packSum_const 10 484 (512-k)]
  have hb : ∀ i j, f i j + (512-k) < 2^10 := fun i j => by have := h i j; omega
  plane_ext (Nat.and_le_right.trans_lt upper_small) fun i j => by
    rw [markers,masked,Nat.add_eq,du,←plane_add,plane_slot hb,byte_hit (h i j) hk]


theorem sum_mod {ι : Type} [Fintype ι] {f g : ι → ℕ}
    (h : ∀ i, f i ≡ g i [MOD 1023]) :
    (∑ i, f i) ≡ (∑ i, g i) [MOD 1023] := by
  unfold Nat.ModEq
  rw [sum_nat_mod univ 1023 f,sum_nat_mod univ 1023 g]
  exact congrArg (· % 1023) (sum_congr rfl fun i _ => h i)

theorem grid_mod (f : Vertex → Vertex → ℕ) :
    plane f ≡ (∑ i, ∑ j, f i j) [MOD 1023] := by
  rw [plane_eq]
  refine sum_mod (fun i => sum_mod fun j => ?_)
  have h1 : (2:ℕ)^10 ≡ 1 [MOD 1023] := by decide
  rw [pow_mul]
  simpa only [one_pow,mul_one] using ((h1.pow (22*i.val+j.val)).mul_left (f i j))

def countGE (z k : ℕ) := Nat.mod (markers z k) 1023

theorem countGE_eq {f : Vertex → Vertex → ℕ} (h : ∀ i j, f i j < 450) {k : ℕ} (hk : k < 450) :
    countGE (plane f) k = pairs (fun i j => if k ≤ f i j then 1 else (0:ℕ)) :=
  let a := fun i j => if i < j then (if k ≤ f i j then 1 else 0) else (0:ℕ)
  have e : pairs (fun _ _ => (1:ℕ)) = 231 := by decide +kernel
  have hab (i j : Vertex) : a i j ≤ if i < j then 1 else (0:ℕ) := by
    unfold a
    split_ifs <;> decide
  have le : ∑ i, ∑ j, a i j ≤ 231 :=
    le_trans (b := pairs (fun _ _ => (1:ℕ)))
      (sum_le_sum fun i _ => sum_le_sum fun j _ => hab i j) e.le
  have small : ∑ i, ∑ j, a i j < 1023 := by omega
  (congrArg (· % 1023) (markers_eq h hk)).trans
    (Eq.trans (grid_mod a) (Nat.mod_eq_of_lt small))

end T22.Split.Lanes
#print axioms T22.Split.Lanes.countGE_eq
