import T22.SplitCheck

/-! Packed split checker adapted from Thomson17-Verify.T17.MapLayers and
the split and mask proofs. This version has 22 labels, 234 graph6 bits,
110-bit vertex-order witnesses and 22-bit link prefix masks. -/
noncomputable section
open CAP CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers

def swapWord (x d m : Nat) : Nat :=
  let z := Nat.land (Nat.xor x (Nat.shiftRight x d)) m
  Nat.xor x (Nat.xor z (Nat.shiftLeft z d))

def stretch (m : Nat) := Nat.land (Nat.mul m (ones 21 22)) (ones 22 22)

def stage (x d m : Nat) :=
  swapWord (swapWord x d (Nat.mul m (ones 22 22))) (Nat.mul 22 d)
    (Nat.mul (Nat.sub (Nat.shiftLeft 1 22) 1) (stretch m))

def switches := [1,2,4,8,16,8,4,2,1]

def route : List Nat → Nat → Nat → Nat
  | [], _, x => x
  | d::l, p, x => route l (Nat.shiftRight p 21) (stage x d (Nat.land 2097151 p))

def validMask (d m : Nat) := Nat.blt (Nat.shiftLeft m d) 4194304 &&
  Nat.beq (Nat.land (Nat.shiftLeft m d) m) 0

def passes : List Nat → Nat → Bool
  | [], _ => true
  | d::l, p => validMask d (Nat.land 2097151 p) && passes l (Nat.shiftRight p 21)

open T22.Rank.Labels (Vertex)

variable {x d m i : ℕ}

theorem swap_forward (hi : m.testBit i = true)
    (lo : d ≤ i → m.testBit (i-d) = false) :
    (swapWord x d m).testBit i = x.testBit (i+d) := by
  change (x ^^^ ((((x ^^^ (x >>> d)) &&& m) ^^^ (((x ^^^ (x >>> d)) &&& m) <<< d)))).testBit i = _
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftLeft,
    Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,hi,Nat.testBit_and]
  have h : (decide (i ≥ d) && ((x ^^^ (x >>> d)).testBit (i-d) && m.testBit (i-d))) = false := by
    by_cases t : d ≤ i
    · simp [lo t]
    · simp [show ¬(i ≥ d) from t]
  rw [h,add_comm i]
  cases x.testBit i <;> cases x.testBit (d+i) <;> rfl

theorem swap_back (hi : m.testBit i = false) (lt : d ≤ i)
    (lo : m.testBit (i-d) = true) :
    (swapWord x d m).testBit i = x.testBit (i-d) := by
  change (x ^^^ ((((x ^^^ (x >>> d)) &&& m) ^^^ (((x ^^^ (x >>> d)) &&& m) <<< d)))).testBit i = _
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftLeft,
    Nat.testBit_and,hi,Bool.and_false,Nat.testBit_and,lo,Nat.testBit_xor,
    Nat.testBit_shiftRight,Nat.add_sub_of_le lt,decide_eq_true lt]
  cases x.testBit i <;> cases x.testBit (i-d) <;> rfl

theorem swap_idle (hi : m.testBit i = false)
    (lo : d ≤ i → m.testBit (i-d) = false) :
    (swapWord x d m).testBit i = x.testBit i := by
  change (x ^^^ ((((x ^^^ (x >>> d)) &&& m) ^^^ (((x ^^^ (x >>> d)) &&& m) <<< d)))).testBit i = _
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftLeft,
    Nat.testBit_and,hi,Bool.and_false,Nat.testBit_and]
  by_cases t : d ≤ i
  · simp [lo t]
  · simp [show ¬(i ≥ d) from t]

theorem general_slot_bit {i j w : ℕ} (hj : j < w) (a : ℕ) :
    (slot w a i).testBit j = a.testBit (w*i+j) := by
  change ((a >>> (w*i)) &&& ((1 <<< w)-1)).testBit j = _
  rw [Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
    decide_eq_true hj,Bool.and_true]

theorem copies {w n k j : ℕ} (hw : 0 < w) (hk : k < n) (hm : m < 2^w) (hj : j < w) :
    (m * ones w n).testBit (w*k+j) = m.testBit j := by
  rw [← general_slot_bit hj,ones_eq w n hw,← packSum_const,
    slot_packSum _ _ _ (fun _ _ => hm) _ hk]

set_option exponentiation.threshold 520 in
theorem stretch_spec (hm : m < 2^21) :
    stretch m = packSum 22 22 (fun i => (m.testBit i).toNat) := by
  let z := m * ones 21 22
  have l : z < 2^(21*22) := by
    unfold z
    rw [ones_eq 21 22 (by decide),←packSum_const]
    exact packSum_lt _ _ _ (fun _ _ => hm)
  have h (k) (hk : k < 22) : z.testBit (22*k) = m.testBit k := by
    by_cases k16 : k < 21
    · rw [show 22*k = 21*k+k by omega]
      exact copies (by decide) hk hm k16
    · have f : k = 21 := by omega
      rw [f,Nat.testBit_lt_two_pow (show z < 2^(22*21) from l),Nat.testBit_lt_two_pow hm]
  have ht : z < 2^(22*22) := by omega
  change z &&& ones 22 22 = _
  rw [ones_eq 22 22 (by decide),← packSum_slot _ _ _ ht,
    packSum_and _ _ _ _ (fun _ _ => slot_lt _ _ _) (fun _ _ => by decide)]
  apply packSum_congr
  intro j hj
  have t : (slot 22 z j).testBit 0 = m.testBit j := by
    rw [general_slot_bit (by decide),add_zero,h j hj]
  rw [← t,Nat.and_one_is_mod,Nat.testBit_zero]
  have le := Nat.mod_lt (slot 22 z j) (by decide : 0 < 2)
  rcases (show slot 22 z j % 2 = 0 ∨ slot 22 z j % 2 = 1 by omega) with e|e <;> simp [e]

theorem rows (hm : m < 2^21) (i j : Vertex) :
    ((2^22-1)*stretch m).testBit (22*i.val+j.val) = m.testBit i.val := by
  have h (i) : (2^22-1) * (m.testBit i).toNat < 2^22 := by cases m.testBit i <;> decide
  rw [← general_slot_bit j.isLt,stretch_spec hm,←packSum_mul,
    slot_packSum _ _ _ (fun i _ => h i) _ i.isLt]
  cases m.testBit i.val
  · simp
  · change ((2^22 - 1) * 1).testBit _ = true
    rw [mul_one,Nat.testBit_two_pow_sub_one,decide_eq_true j.isLt]
variable {d m : ℕ}

def peer (d m j : ℕ) :=
  if m.testBit j then j + d
  else if d ≤ j ∧ m.testBit (j-d) then j - d else j

structure StageOK (d m : ℕ) : Prop where
  small : m < 2^21
  legal : validMask d m = true

namespace StageOK

variable (h : StageOK d m)
include h

theorem good {j} (hit : m.testBit j = true) : j + d < 22 := by
  have e : (m <<< d).testBit (j+d) = true := by
    rw [Nat.testBit_shiftLeft];simp [hit]
  have b : m <<< d < 2^22 := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h.legal).1
  by_contra hn
  have le : 2^22 ≤ 2^(j+d) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (b.trans_le le)).symm.trans e)

theorem previous {j} (hit : m.testBit j = true) (l : d ≤ j) :
    m.testBit (j-d) = false := by
  have hz : ((m <<< d) &&& m) = 0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h.legal).2
  have e := congrArg (fun x : ℕ => x.testBit j) hz
  simp [Nat.testBit_and,Nat.testBit_shiftLeft,hit,l] at e
  exact e

theorem returns {j} (hit : m.testBit j = true) : peer d m (j+d) = j := by
  have no : m.testBit (j+d) = false := Bool.eq_false_iff.mpr fun hj => by
    have e := h.previous hj (Nat.le_add_left _ _)
    simp [hit] at e
  simp [peer,no,hit]

theorem bounded (j : Vertex) : peer d m j.val < 22 := by
  unfold peer
  split_ifs with e l
  · exact h.good e
  · exact lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
  · exact j.isLt

theorem inv (j) : peer d m (peer d m j) = j := by
  by_cases hi : m.testBit j = true
  · rw [show peer d m j = j+d by simp [peer,hi]]
    exact h.returns hi
  by_cases e : d ≤ j ∧ m.testBit (j-d)
  · rw [show peer d m j = j-d by simp [peer,hi,e]]
    simp [peer,e.2,Nat.sub_add_cancel e.1]
  simp [peer,hi,e]

def perm : Equiv.Perm Vertex where
  toFun j := ⟨peer d m j.val,h.bounded j⟩
  invFun j := ⟨peer d m j.val,h.bounded j⟩
  left_inv _ := Fin.ext (h.inv _)
  right_inv _ := Fin.ext (h.inv _)

theorem horizontal (X : ℕ) (i j : Vertex) :
    (swapWord X d (m * ones 22 22)).testBit (22*i.val+j.val) =
      X.testBit (22*i.val+(h.perm j).val) := by
  have hm : m < 2^22 := lt_trans h.small (by decide)
  have bit (a : Vertex) : (m * ones 22 22).testBit (22*i.val+a.val) = m.testBit a.val :=
    copies (by decide) i.isLt hm a.isLt
  have lower (t : d ≤ 22*i.val+j.val) :
      (m * ones 22 22).testBit (22*i.val+j.val-d) = true ↔
        d ≤ j.val ∧ m.testBit (j.val-d) = true := by
    by_cases dj : d ≤ j.val
    · rw [Nat.add_sub_assoc dj,copies (by decide) i.isLt hm
        (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt),and_iff_right dj]
    · have ny : ¬(m * ones 22 22).testBit (22*i.val+j.val-d) = true := by
        intro z
        let a := 22*i.val+j.val-d
        have ha : a / 22 < 22 := by unfold a;omega
        have eq : a = 22*(a/22)+a%22 := by omega
        change (m * ones 22 22).testBit a = true at z
        rw [eq,copies (by decide) ha hm (Nat.mod_lt a (by decide))] at z
        have t' := h.good z
        unfold a at t'
        omega
      simp [ny,dj]
  change _ = X.testBit (22*i.val+peer d m j.val)
  rw [peer]
  split_ifs with hi e
  · rw [← add_assoc]
    exact swap_forward ((bit _).trans hi) fun t =>
      Bool.eq_false_iff.mpr fun hit => by
        have a := (lower t).mp hit
        rw [h.previous hi a.1] at a
        exact Bool.false_ne_true a.2
  · rw [← Nat.add_sub_assoc e.1]
    exact swap_back ((bit _).trans (Bool.eq_false_iff.mpr hi)) (by omega)
      ((lower (by omega)).mpr e)
  · exact swap_idle ((bit _).trans (Bool.eq_false_iff.mpr hi))
      fun t => Bool.eq_false_iff.mpr (mt (lower t).mp e)

theorem vertical (X : ℕ) (i j : Vertex) :
    (swapWord X (22*d) ((2^22-1)*stretch m)).testBit (22*i.val+j.val) =
      X.testBit (22*(h.perm i).val+j.val) := by
  have bit := rows h.small i j
  have lower (t : 22*d ≤ 22*i.val+j.val) :
      ((2^22-1)*stretch m).testBit (22*i.val+j.val-22*d) = m.testBit (i.val-d) := by
    let k : Vertex := ⟨i.val-d,by omega⟩
    rw [show 22*i.val+j.val-22*d = 22*k.val+j.val by dsimp [k];omega,rows h.small k j]
  change _ = X.testBit (22*peer d m i.val+j.val)
  rw [peer]
  split_ifs with hi e
  · rw [show 22*(i.val+d)+j.val = 22*i.val+j.val+22*d by omega]
    exact swap_forward (bit.trans hi) fun t => (lower t).trans (h.previous hi (by omega))
  · rw [show 22*(i.val-d)+j.val = 22*i.val+j.val-22*d by omega]
    exact swap_back (bit.trans (Bool.eq_false_iff.mpr hi)) (by omega)
      ((lower (by omega)).trans e.2)
  · exact swap_idle (bit.trans (Bool.eq_false_iff.mpr hi))
      fun t => (lower t).trans (Bool.eq_false_iff.mpr fun a => e ⟨by omega,a⟩)

theorem transform (X : ℕ) (i j : Vertex) :
    (stage X d m).testBit (22*i.val+j.val) =
      X.testBit (22*(h.perm i).val+(h.perm j).val) :=
  (h.vertical (swapWord X d (m * ones 22 22)) i j).trans (h.horizontal _ _ _)

end StageOK

end T22.Split.Layers
