import T22.SplitStarMarks

/-! Packed adjacency update for inserting a four. The entire new matrix
uses a cleared edge, one row and one column. -/
noncomputable section
namespace T22.Split.Stars
open Layers CAP T22.Rank.Labels

def bitAt (i : ℕ) := Nat.shiftLeft 1 i

def wing (q : Graph) (i j : Vertex) :=
  Nat.lor (Nat.lor (bitAt i.val) (bitAt j.val)) (Nat.land (parent q i) (parent q j))

def hole (i j : Vertex) :=
  Nat.lor (bitAt (Nat.add (Nat.mul 22 i.val) j.val)) (bitAt (Nat.add (Nat.mul 22 j.val) i.val))

def sew (q n r : ℕ) (i j : Vertex) :=
  Nat.lor (Nat.land (matrix q) (Nat.xor (mask 484) (hole i j)))
    (Nat.lor (Nat.shiftLeft r (Nat.mul 22 n)) (Nat.mul (bitAt n) (stretch r)))

def row (z : ℕ) : Table := fun k => slot 22 z k.val

variable {q n r : ℕ} {i j : Vertex}

theorem at_bit (k u : ℕ) : (bitAt k).testBit u = decide (k=u) := by
  simp [bitAt,Nat.one_shiftLeft,Nat.testBit_two_pow]

theorem wing_bit (hq : layout q = true) (i j k : Vertex) :
    (wing q i j).testBit k.val = rim (edge q) i j k := by
  simp only [wing,Nat.lor_eq,Nat.land_eq,Nat.testBit_or,Nat.testBit_and,at_bit,
    parent,slot_bit,layout_bit hq,rim]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,beq_iff_eq]
  grind

theorem hole_bit (i j a b : Vertex) :
    (hole i j).testBit (22*a.val+b.val) =
      (((a == i) && (b == j)) || ((b == i) && (a == j))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hole,Nat.lor_eq,Nat.add_eq,Nat.mul_eq,Nat.testBit_or,at_bit,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,←Fin.val_inj]
  omega

theorem row_bit (hr : r < 2^21) (n : ℕ) (a b : Vertex) :
    (r <<< (22*n)).testBit (22*a.val+b.val) = ((a.val == n) && r.testBit b.val) := by
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy a.val n with l|e|g
  · simp [l.ne,show ¬ 22*a.val+b.val ≥ 22*n by omega]
  · simp [e]
  · have zero := Nat.testBit_lt_two_pow
      (hr.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (show 21 ≤ 22*a.val+b.val-22*n by omega)))
    simp [g.ne',zero]

theorem col_bit (hr : r < 2^21) (hn : n < 22) (a b : Vertex) :
    ((bitAt n)*(stretch r)).testBit (22*a.val+b.val) =
      ((b.val == n) && r.testBit a.val) := by
  have bd (u) : bitAt n * (r.testBit u).toNat < 2^22 := by
    change (1 <<< n) * (r.testBit u).toNat < 2^22
    rw [Nat.shiftLeft_eq,one_mul]
    cases r.testBit u
    · simp
    · simpa using (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hn)
  rw [← general_slot_bit b.isLt,stretch_spec hr,←packSum_mul,
    slot_packSum _ _ _ (fun u _ => bd u) _ a.isLt]
  cases r.testBit a.val
  · simp
  · simp only [Bool.toNat_true,mul_one,at_bit,Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,beq_iff_eq,eq_comm]

theorem sewn (free : Vacant q n) (hq : layout q = true) (hn : n < 22)
    (hr : wing q i j < 2^21) :
    Word (row (sew q n (wing q i j) i j)) = star (edge q) n i j := by
  funext a b
  have h : (mask 484).testBit (22*a.val+b.val) = true := by
    rw [mask_eq,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega)]
  have off {x : Vertex} (e : x.val=n) (y : Vertex) : edge q y x = false :=
    (show x = vertex n from Fin.ext (e.trans (Nat.mod_eq_of_lt hn).symm)) ▸ free y
  have left {x : Vertex} (e : x.val=n) (y : Vertex) : edge q x y = false :=
    (edge_sym q _ _).trans (off e y)
  have sh (x y : ℕ) : Nat.shiftLeft x y = (x <<< y) := rfl
  simp only [Word,row,slot_bit,sew,Nat.lor_eq,Nat.land_eq,Nat.xor_eq,Nat.mul_eq,
    sh,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
    layout_bit hq,h,hole_bit,row_bit hr,col_bit hr hn,wing_bit hq,Layers.star]
  by_cases ea : a.val = n
  · by_cases eb : b.val = n
    · have ab : a=b := Fin.ext (ea.trans eb.symm)
      simp [ab,eb,off eb]
    · have ne : (b.val == n) = false := Bool.eq_false_iff.mpr fun t => eb (eq_of_beq t)
      simp [ea,ne,left ea]
  · have ne : (a.val == n) = false := Bool.eq_false_iff.mpr fun t => ea (eq_of_beq t)
    by_cases eb : b.val = n
    · simp [ne,eb,off eb]
    · have ne' : (b.val == n) = false := Bool.eq_false_iff.mpr fun t => eb (eq_of_beq t)
      simp [ne,ne']

theorem swapped (G : AdjTable) (n : ℕ) (i j : Vertex) :
    star G n i j = star G n j i := by
  have e (k : Vertex) : rim G i j k = rim G j i k := by
    rw [rim,rim,Bool.or_comm (k == i),Bool.and_comm (G i k)]
  funext a b
  simp only [Layers.star,e]
  rw [Bool.and_comm (a == i),Bool.and_comm (b == i),Bool.or_comm ((b == j) && (a == i))]

end T22.Split.Stars
#print axioms T22.Split.Stars.sewn
