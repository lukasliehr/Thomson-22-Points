import T22.SplitGraph
import CAP.Core.PackedLemmas

/-! Packed split checker adapted from Thomson17-Verify.T17.MapLayers and
the split and mask proofs. This version has 22 labels, 234 graph6 bits,
110-bit vertex-order witnesses and 22-bit link prefix masks. -/
noncomputable section
open CAP CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers

def digit (w : Nat) (i : Vertex) : Nat := Nat.land 31 (Nat.shiftRight w (5 * i.val))

def applyCode (w : Nat) (i : Vertex) : Vertex := vertex (digit w i)

structure Code where
  fwd : Nat
  rev : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def Code.fn (p : Code) := applyCode p.fwd

def Code.valid (p : Code) : Bool :=
  allV fun i =>
    (Nat.blt (digit p.fwd i) 22 && Nat.blt (digit p.rev i) 22) &&
    ((applyCode p.rev (p.fn i) == i) && (p.fn (applyCode p.rev i) == i))

def Code.perm (p : Code) (h : p.valid = true) : Vertex ≃ Vertex where
  toFun := p.fn
  invFun := applyCode p.rev
  left_inv i := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allV_sound h i)).2).1
  right_inv i := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allV_sound h i)).2).2


structure Reply where
  s : Nat
  r : Nat
  idx : Nat
  perm : Code

structure Ring where
  d : Nat
  order : Code
  replies : List Reply

structure Row where
  g : Graph
  rings : List Ring

def pos (R : Ring) (i : Vertex) := (applyCode R.order.rev i).val

def cycles (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  R.order.valid && Nat.ble 4 R.d && Nat.blt R.d n &&
  allV (fun j => (edge q i (R.order.fn j) == Nat.blt j.val R.d)) &&
  allBelow (fun j => edge q (R.order.fn (vertex j))
    (R.order.fn (vertex ((j+1)%R.d)))) R.d

def legal (R : Ring) (s r : Nat) : Bool :=
  Nat.ble (s+2) r && !((s == 0) && (r+1 == R.d))

def newEdge (q : Graph) (n : Nat) (i : Vertex) (R : Ring) (s r : Nat)
    (a b : Vertex) : Bool :=
  let near := fun z => (z == i) || (Nat.ble s (pos R z) && Nat.ble (pos R z) r)
  let move := fun z => Nat.blt s (pos R z) && Nat.blt (pos R z) r
  if a.val == n then near b
  else if b.val == n then near a
  else edge q a b && !(((a == i) && move b) || ((b == i) && move a))

def matrix (g : Graph) := Nat.shiftRight g 234
def aligned (p : Code) := Nat.shiftRight p.fwd 110

def layout (g : Graph) := allPairs fun i j =>
  (Nat.beq (slot 1 (matrix g) (22*i.val+j.val)) 1) == edge g i j

theorem layout_bit {g : Graph} (h : layout g = true) (i j : Vertex) :
    (matrix g).testBit (22*i.val+j.val) = edge g i j := by
  rw [← eq_of_beq (allPairs_sound h i j),slot_eq,Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp [Nat.beq_eq]

theorem slot_bit (a : ℕ) (i j : Vertex) :
    (slot 22 a i.val).testBit j.val = a.testBit (22*i.val+j.val) := by
  change ((a >>> (22*i.val)) &&& (2^22-1)).testBit j.val = _
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
    decide_eq_true j.isLt,Bool.and_true]

theorem edge_sym (q : Graph) (a b : Vertex) : edge q a b = edge q b a := by
  rcases lt_trichotomy a.val b.val with h|h|h
  · simp [edge,Nat.blt_eq,h,not_lt_of_ge h.le]
  · rw [Fin.ext h]
  · simp [edge,Nat.blt_eq,h,not_lt_of_ge h.le]

theorem newEdge_sym (q n i R s r) (a b : Vertex) :
    newEdge q n i R s r a b = newEdge q n i R s r b a := by
  unfold newEdge
  dsimp only
  split_ifs with h k
  · rw [show a = b by exact Fin.ext ((beq_iff_eq.mp h).trans (beq_iff_eq.mp k).symm)]
  · rfl
  · rfl
  · rw [edge_sym q a b,Bool.or_comm]

def val (w j : Nat) := Nat.land 31 (Nat.shiftRight w (Nat.mul 5 j))
def bit (x k : Nat) := Nat.land 1 (Nat.shiftRight x k)
theorem bit_iff (x k : ℕ) : Nat.beq (bit x k) 1 = x.testBit k := by
  apply Bool.eq_iff_iff.mpr
  change Nat.beq (1 &&& (x >>> k)) 1 = true ↔ _
  simp [Nat.beq_eq,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : Nat} {p : Code}
theorem ring_pos (hc : cycles q n i R = true) (j : Vertex) :
    digit R.order.rev j = pos R j ∧ edge q i j = Nat.blt (digit R.order.rev j) R.d := by
  obtain ⟨t,_⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp t
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).1
  have ok := (Bool.and_eq_true_iff.mp (allV_sound valid j)).1
  have val : pos R j = digit R.order.rev j := Nat.mod_eq_of_lt
    (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).2)
  have hp := (R.order.perm valid).apply_symm_apply j
  change R.order.fn (applyCode R.order.rev j) = j at hp
  exact ⟨val.symm,by
    have et := eq_of_beq (allV_sound b (applyCode R.order.rev j))
    rw [hp] at et
    rw [et,← val];rfl⟩

def pref (r : Ring) (i : Nat) :=
  slot 22 (Nat.shiftRight r.order.fwd 110) i

def prefixOK (r : Ring) :=
  Nat.beq (pref r 0) 0 && allBelow (fun i =>
    Nat.beq (pref r (Nat.succ i))
      (Nat.lor (pref r i) (Nat.shiftLeft 1 (digit r.order.fwd (vertex i))))) r.d

theorem prefix_bit {R : Ring} (ok : prefixOK R = true) (hp : R.order.valid = true)
    (rd : R.d < 22) (j : Vertex) (k : ℕ) (hk : k ≤ R.d) :
    (pref R k).testBit j.val = Nat.blt (pos R j) k := by
  obtain ⟨zero,h⟩ := Bool.and_eq_true_iff.mp ok
  induction k with
  | zero => rw [Nat.eq_of_beq_eq_true zero]; simp [Bool.eq_false_iff,Nat.blt_eq]
  | succ n ih =>
    have e := Nat.eq_of_beq_eq_true ((allBelow_iff _ _).mp h n hk)
    have hn : n < 22 := Nat.lt_trans hk rd
    have ht : digit R.order.fwd (vertex n) < 22 :=
      Nat.blt_eq.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (allV_sound hp (vertex n))).1).1
    let p := R.order.perm hp
    have he : digit R.order.fwd (vertex n) = (p (vertex n)).val :=
      (Nat.mod_eq_of_lt ht).symm
    have cmp : digit R.order.fwd (vertex n) = j.val ↔ n = pos R j := by
      rw [he, Fin.val_inj, ← Equiv.eq_symm_apply]
      change vertex n = p.symm j ↔ n = (p.symm j).val
      rw [← Fin.val_inj,show (vertex n).val = n from Nat.mod_eq_of_lt hn]
    rw [e]
    change ((pref R n) ||| (1 <<< _)).testBit j.val = _
    rw [Nat.testBit_or, ih (by omega),Nat.one_shiftLeft,Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Nat.blt_eq,decide_eq_true_eq,cmp]
    omega

def activeRow (_i : Vertex) (n : Nat) (R : Ring) (s r : Nat) :=
  Nat.lor (Nat.shiftLeft 1 n) (Nat.xor (pref R R.d) (Nat.xor (pref R r) (pref R (s+1))))

def freshRow (i : Vertex) (R : Ring) (s r : Nat) :=
  Nat.lor (Nat.shiftLeft 1 i.val) (Nat.xor (pref R (r+1)) (pref R s))


end T22.Split.Layers
