import T22.SplitDecode
import T22.SplitRoute

/-! Packed split checker adapted from Thomson17-Verify.T17.MapLayers and
the split and mask proofs. This version has 22 labels, 234 graph6 bits,
110-bit vertex-order witnesses and 22-bit link prefix masks. -/
noncomputable section
open CAP CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers

inductive Bank where
  | leaf (g : Graph)
  | branch (cut : ℕ) (lo hi : Bank)

def Bank.list : Bank → List Graph
  | .leaf g => [g]
  | .branch _ lo hi => lo.list ++ hi.list

def Bank.count : Bank → ℕ
  | .leaf _ => 1
  | .branch _ lo hi => Nat.add lo.count hi.count

def Bank.good : Bank → Bool
  | .leaf _ => true
  | .branch k lo hi => Nat.beq k lo.count && lo.good && hi.good

def Bank.lookup : Bank → ℕ → Option Graph
  | .leaf g,i => if Nat.beq i 0 then some g else none
  | .branch k lo hi,i => if Nat.blt i k then lo.lookup i else hi.lookup (Nat.sub i k)

theorem Bank.length (b : Bank) : b.list.length = b.count := by
  induction b with
  | leaf => rfl
  | branch _ _ _ l r => rw [list,List.length_append,l,r,count]; rfl

theorem Bank.correct (b : Bank) (h : b.good = true) (j : ℕ) :
    b.lookup j = b.list[j]? := by
  induction b generalizing j with
  | leaf => cases j <;> rfl
  | branch k a b l r =>
    simp only [good,Bool.and_eq_true,Nat.beq_eq] at h
    rw [lookup,list]
    have hk := h.1.1.trans a.length.symm
    by_cases q : j < k
    · rw [if_pos (Nat.blt_eq.mpr q),List.getElem?_append_left (q.trans_eq hk)]
      exact l h.1.2 j
    · rw [if_neg (fun e => q (Nat.blt_eq.mp e)),List.getElem?_append_right]
      · rw [← hk];exact r h.2 _
      · exact hk.symm.trans_le (le_of_not_gt q)


def Bank.layouts : Bank → Bool
  | .leaf g => Decode.valid g
  | .branch _ lo hi => lo.layouts && hi.layouts

theorem Bank.checked {b : Bank} (h : b.layouts = true) {q} (hq : q ∈ b.list) : layout q = true := by
  induction b with
  | leaf g =>
    have e : q = g := List.mem_singleton.mp hq
    exact e.symm ▸ Decode.sound (g := g) h
  | branch _ a b i j =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    exact (List.mem_append.mp hq).elim (i u) (j v)

def checkLink (q : Graph) (n : ℕ) (i : Vertex) (R : Ring) : Bool :=
  let m := matrix q
  let row := Nat.shiftRight m (Nat.mul 22 i.val)
  let f := R.order.fwd
  let d := R.d
  Nat.ble 4 d && Nat.blt d n && Nat.beq (pref R 0) 0 &&
  allBelow (fun j =>
    let z := val f j
    Nat.blt z 22 &&
    Nat.beq (val R.order.rev z) j &&
    (Nat.beq (bit row z) 1 == Nat.blt j d) &&
    (!Nat.blt j d ||
     (Nat.beq (bit m (Nat.add (Nat.mul 22 z) (val f (Nat.mod (Nat.succ j) d)))) 1 &&
       Nat.beq (pref R (Nat.succ j)) (Nat.lor (pref R j) (Nat.shiftLeft 1 z))))) 22

def address (s r : Nat) :=
  Nat.add (Nat.div (Nat.mul (Nat.sub r 1) (Nat.sub r 2)) 2) s

variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring}

theorem links_ok (hn : n < 22) (hq : layout q = true) (h : checkLink q n i R = true) :
    cycles q n i R = true ∧ prefixOK R = true := by
  unfold checkLink at h
  dsimp only at h
  obtain ⟨u,c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨v,pre⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp v
  have hd := (Nat.blt_eq.mp hi).trans hn
  have tests (j : Vertex) := (allBelow_iff _ _).mp c j.val j.isLt
  have ok (j : Vertex) : digit R.order.fwd j < 22 :=
    Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (tests j)).1).1).1
  have e (j : Vertex) : (R.order.fn j).val = digit R.order.fwd j := Nat.mod_eq_of_lt (ok j)
  have back (j : Vertex) : digit R.order.rev (R.order.fn j) = j.val := by
    change val R.order.rev (R.order.fn j).val = _
    rw [e]
    exact Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (tests j)).1).1).2
  have inv (j : Vertex) : applyCode R.order.rev (R.order.fn j) = j :=
    Fin.ext (by rw [applyCode,vertex,back]; exact Nat.mod_eq_of_lt j.isLt)
  have surj := (Finite.injective_iff_surjective (f:=R.order.fn)).mp (Function.LeftInverse.injective inv)
  have valid : R.order.valid = true := by
    unfold Code.valid allV
    refine (allBelow_iff _ _).mpr (fun j _ => ?_)
    obtain ⟨k,hk⟩ := surj (vertex j)
    rw [← hk]
    simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq,inv,back]
    exact ⟨⟨ok _,k.isLt⟩,trivial,trivial⟩
  have succ (j : ℕ) (hj : j < R.d) :
      edge q (R.order.fn (vertex j)) (R.order.fn (vertex ((j+1)%R.d))) = true ∧
      Nat.beq (pref R (Nat.succ j)) (Nat.lor (pref R j)
        (Nat.shiftLeft 1 (digit R.order.fwd (vertex j)))) = true := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp c j (hj.trans hd))).2).resolve_left
        (by rw [Nat.blt_eq.mpr hj];decide))
    have eq (k : ℕ) (hk : k < 22) : (R.order.fn (vertex k)).val = val R.order.fwd k :=
      by rw [e]; change val _ (vertex k).val = _; rw [show (vertex k).val = k from Nat.mod_eq_of_lt hk]
    constructor
    · rw [← layout_bit hq,eq _ (hj.trans hd),eq _ ((Nat.mod_lt _ (by omega)).trans hd),← bit_iff]
      exact a
    · rw [show digit R.order.fwd (vertex j) = val R.order.fwd j from (e _).symm.trans (eq _ (hj.trans hd))]
      exact b
  have row (j : Vertex) : edge q i (R.order.fn j) = Nat.blt j.val R.d := by
    rw [← layout_bit hq,e,← Nat.testBit_shiftRight,← bit_iff]
    exact eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (tests j)).1).2
  refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨pre,(allBelow_iff _ _).mpr fun j hj => (succ _ hj).2⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨valid,lo⟩,hi⟩,
     (allBelow_iff _ _).mpr (fun _ _ => beq_iff_eq.mpr (row _))⟩,
    (allBelow_iff _ _).mpr fun j hj => (succ _ hj).1⟩

end T22.Split.Layers
