import T22.HybridRoll
import T22.LocalMeshCount
import CAP.Core.PackedLemmas

/-! Transpose only the degree tests. The original 234-bit graph slots
stay in place. Each worker sees all 1024 adjacency matrices in a block. -/
noncomputable section
namespace T22.Census.Sweep
open CAP Finset Rank.Labels
open T22.Price
set_option maxHeartbeats 1000000
set_option Elab.async false
def slots : ℕ := 1024
def grid := ones 234 slots
def plane (w p : ℕ) := Nat.land (Nat.shiftRight w p) grid
def spot (u v : ℕ) := 233 - (u + v * (v-1)/2)
def lane (w : ℕ) (u v : Vertex) :=
  if Nat.blt u.val v.val then plane w (spot u.val v.val)
  else if Nat.blt v.val u.val then plane w (spot v.val u.val) else 0
def valence (w : ℕ) (i : Vertex) := Lanes.add (lane w i)
def ge (d k : ℕ) := plane (Nat.add d (Nat.mul (128-k) grid)) 7
def penalty (d : ℕ) :=
  Nat.add (Nat.sub grid (ge d 5)) (Nat.add (ge d 7) (Nat.mul 3 (ge d 8)))
def total (w : ℕ) :=
  Lanes.add fun i : Vertex => frcN (valence w i) penalty
def deny (w : ℕ) := ge (total w) 4

def pack (f : ℕ → ℕ) := packSum 234 slots f
def row (w : ℕ) := slot 234 w
theorem grid_eq : grid = pack (fun _ => 1) := ones_eq _ _ (by decide)

theorem sample (w p j : ℕ) (hp : p < 234) :
    slot 234 (w >>> p) j &&& 1 = ((row w j).testBit p).toNat := by
  have h : (row w j).testBit p = (w >>> (234*j)).testBit p := by
    simp only [row,slot,Nat.land_eq,Nat.shiftRight_eq,Nat.testBit_and,
      mask_eq,Nat.mul_eq,Nat.testBit_two_pow_sub_one,hp,decide_true,Bool.and_true]
  rw [h,Nat.and_one_is_mod,slot_eq,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^234),
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,add_comm p,
    Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add]
  have hq := Nat.mod_lt (w / 2^(234*j+p)) (by decide : 0 < 2)
  rcases (by omega : w / 2^(234*j+p) % 2 = 0 ∨ w / 2^(234*j+p) % 2 = 1)
    with h0|h0 <;> rw [h0] <;> rfl

theorem plane_eq (w p : ℕ) (hp : p < 234) :
    plane w p = pack (fun j => ((row w j).testBit p).toNat) := by
  have hl : plane w p < 2^(234*slots) :=
    Nat.and_le_right.trans_lt (by rw [grid_eq];exact packSum_lt 234 slots (fun _ => 1) (by intros;decide))
  rw [←packSum_slot _ _ _ hl,pack]
  refine packSum_congr _ _ fun j hj => ?_
  have e : row (plane w p) j = slot 234 (w >>> p) j &&& row grid j := by
    simp only [row,plane,slot,Nat.land_eq,Nat.shiftRight_eq,Nat.shiftRight_and_distrib,Nat.and_assoc]
    rw [← Nat.and_assoc (mask 234),Nat.and_comm (mask 234),Nat.and_assoc,Nat.and_self]
  have a : row grid j = 1 := by
    rw [row,grid_eq,pack,slot_packSum _ _ _ (by intros;decide) _ hj]
  exact e.trans (by rw [a,sample w p j hp])

theorem hit (w u v : ℕ) :
    (upper w u v).toNat = (w.testBit (spot u v)).toNat := by
  simp only [upper,spot,Nat.land_eq,Nat.shiftRight_eq,Nat.and_comm 1,
    Nat.and_one_is_mod,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp only [Nat.beq_eq,decide_eq_true_eq])

theorem lane_eq (w : ℕ) (u v : Vertex) :
    lane w u v = pack (fun j => (edge (row w j) u v).toNat) := by
  have lt (a b : ℕ) : spot a b < 234 := by unfold spot;omega
  by_cases h : Nat.blt u.val v.val = true
  · simp only [lane,edge,h,if_true,hit,plane_eq _ _ (lt _ _)]
  · by_cases e : Nat.blt v.val u.val = true
    · simp only [lane,edge,if_neg h,e,↓reduceIte,Bool.true_and,hit,plane_eq _ _ (lt _ _)]
    · simp [lane,edge,h,e,pack,packSum]

theorem valence_eq (w : ℕ) (i : Vertex) :
    valence w i = pack (fun j => Rank.degree (row w j) i) := by
  simp only [valence,Lanes.add_spec,lane_eq,pack,Rank.degree_eq,packSum_sum]

theorem valence_le (w : ℕ) (i : Vertex) : Rank.degree w i ≤ 22 := by
  rw [Rank.degree_eq]
  exact (sum_le_sum (g:=fun _ => 1) (fun j _ => by cases edge w i j <;> decide)).trans_eq (by simp [Vertex])

def high (k d : ℕ) := if k ≤ d then 1 else 0
theorem ge_eq {f : ℕ → ℕ} (hf : ∀ j, f j < 128) (k : ℕ) (hk : k ≤ 128) :
    ge (pack f) k = pack (fun j => high k (f j)) := by
  rw [ge,plane_eq _ _ (by decide),Nat.add_eq,Nat.mul_eq,grid_eq]
  unfold pack
  rw [←packSum_const,←packSum_add]
  apply packSum_congr
  intro j hj
  have h := hf j
  rw [row,slot_packSum _ _ _ (by intro i _;have := hf i;omega) _ hj,Nat.testBit_eq_decide_div_mod_eq]
  unfold high
  have k2 : f j + (128 - k) < 256 := by omega
  split <;> simp <;> omega

def cost (d : ℕ) := 1 - high 5 d + (high 7 d + 3 * high 8 d)
theorem penalty_eq (w : ℕ) (i : Vertex) :
    penalty (valence w i) = pack (fun j => cost (Rank.degree (row w j) i)) := by
  have h (j : ℕ) : Rank.degree (row w j) i < 128 := by have := valence_le (row w j) i;omega
  rw [penalty,valence_eq,ge_eq h 5 (by decide),ge_eq h 7 (by decide),ge_eq h 8 (by decide),
    grid_eq,Nat.add_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
  unfold pack cost
  rw [packSum_sub _ _ _ _ (by intros;unfold high;split <;> decide),←packSum_mul,←packSum_add,←packSum_add]

def level (w : ℕ) := ∑ i, cost (Rank.degree w i)
theorem total_eq (w : ℕ) : total w = pack (fun j => level (row w j)) := by
  simp only [total,Lanes.add_spec,show ∀ (n : ℕ) (f : ℕ → ℕ),frcN n f = f n from fun _ _ => rfl,
    penalty_eq,pack,level,packSum_sum]

theorem cost_limit (d : ℕ) : cost d ≤ 4 := by
  unfold cost high
  split_ifs <;> omega

theorem level_limit (w : ℕ) : level w < 128 :=
  lt_of_le_of_lt (sum_le_sum (s:=univ) (fun i _ => cost_limit (Rank.degree w i))) (by norm_num [Rank.Label,Vertex])

theorem level_live {q : ℕ} (v : Rank.ValidCounts q) (e : Price.MeshGate.Eligible 3 q) :
    level q ≤ 3 := by
  have eq (i : Vertex) :
      cost (Rank.degree q i) = (if Rank.degree q i = 4 then 1 else 0) +
        (if Rank.degree q i = 7 then 1 else 0) := by
    have h := (v.deg i).1
    have k := e.1 i
    unfold cost high
    split_ifs <;> omega
  have l : level q = Price.MeshGate.level q 4 + Price.MeshGate.level q 7 := by
    simp only [level,eq,sum_add_distrib,sum_boole,Price.MeshGate.level,Nat.cast_id]
  exact l.trans_le e.2

theorem deny_live (w j : ℕ) (hj : j < slots)
    (v : Rank.ValidCounts (row w j)) (e : Price.MeshGate.Eligible 3 (row w j)) :
    row (deny w) j = 0 := by
  rw [deny,total_eq,ge_eq (fun _ => level_limit _) _ (by decide),row,pack,
    slot_packSum _ _ _ (by intros;unfold high;split <;> decide) _ hj]
  exact if_neg (Nat.not_le_of_gt (Nat.lt_succ_of_le (level_live v e)))

#print axioms deny_live
end T22.Census.Sweep
