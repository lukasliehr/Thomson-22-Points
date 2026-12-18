import T22.SplitTie
import T22.SplitFanCheck

/-! Numeric family gate for equal endpoint scores. A proposed exception e
is allowed to be the unique neighbor below the second threshold. -/
noncomputable section
namespace T22.Split.Layers
open Finset CAP.Enum T22.Rank.Labels

def upperMark (G : AdjTable) (i c : Vertex) := (hood G c).card + (G i c).toNat

theorem mark_le {G : AdjTable} {i a b : Vertex}
    (ia : G i a = true) (ib : G i b = true) (c : Vertex) :
    newVal G a b c ≤ upperMark G i c :=
  Nat.add_le_add_left
    (if e : c = a ∨ c = b then
      have g : G i c = true := e.elim (fun h => h.symm ▸ ia) (fun h => h.symm ▸ ib)
      by rw [if_pos e,g];decide
    else by rw [if_neg e]; exact Nat.zero_le _) _

def Few (G : AdjTable) (i c d e : Vertex) :=
  ∀ j, G i j = true →
      min (upperMark G i c) (upperMark G i d) ≤ (hood G j).card+1 ∧
      (j = e ∨ max (upperMark G i c) (upperMark G i d) ≤ (hood G j).card)

theorem Few.wins {G : AdjTable} {i c d e : Vertex} (h : Few G i c d e) :
    Wins G i c d :=
  fun a b ne ia ib _ =>
    have ha := h _ ia
    have hb := h _ ib
    have hc := mark_le ia ib c
    have hd := mark_le ia ib d
    have h₁ : min (newVal G a b c) (newVal G a b d) ≤
        min ((hood G a).card+1) ((hood G b).card+1) :=
      (min_le_min hc hd).trans (le_min ha.1 hb.1)
    have h₂ : max (newVal G a b c) (newVal G a b d) <
        max ((hood G a).card+1) ((hood G b).card+1) :=
      (max_le_max hc hd).trans_lt <|
        ha.2.elim
          (fun k => lt_max_of_lt_right <|
            Nat.lt_succ_of_le (hb.2.resolve_left fun t => ne (k.trans t.symm)))
          (fun l => lt_max_of_lt_left <| Nat.lt_succ_of_le l)
    by unfold priority;omega

def adjusted (m : Table) (i c : Vertex) :=
  Nat.add (population (m c)) (bit (m i) c.val)

def item (m : Table) (i c d e j : Vertex) :=
  let l := adjusted m i c
  let u := adjusted m i d
  !testEdge m i j ||
    (Nat.ble (min l u) (Nat.succ (population (m j))) &&
      ((j == e) || Nat.ble (max l u) (population (m j))))

def two (m : Table) (i c d e : Vertex) := allV (item m i c d e)

theorem adjusted_eq (m : Table) (i c : Vertex) :
    adjusted m i c = upperMark (Word m) i c :=
  congrArg₂ Nat.add (pop_degree _ _) (bit_of_test _ _)

theorem two_ok {m : Table} {i c d e : Vertex} (ok : two m i c d e = true) :
    Few (Word m) i c d e :=
  fun j hj =>
    have z : (!testEdge m i j ||
        (Nat.ble (min (adjusted m i c) (adjusted m i d)) (Nat.succ (population (m j))) &&
        ((j == e) || Nat.ble (max (adjusted m i c) (adjusted m i d)) (population (m j))))) = true :=
      allV_sound (f:=item m i c d e) ok j
    have r := (Bool.or_eq_true_iff.mp z).resolve_left (by
      simp only [testEdge,bit_iff,show (m i).testBit j.val = true from hj,Bool.not_true,Bool.false_eq_true,not_false_eq_true])
    by simpa only [adjusted_eq,Nat.ble_eq,pop_degree,Bool.and_eq_true_iff,
      Bool.or_eq_true_iff, beq_iff_eq] using r


def tied (m : Table) (i x y a b w u : Vertex) :=
  let avoid := (x != i) && (y != i) && !testEdge m i x && !testEdge m i y
  avoid && corners m x y a b && noSquare m x y a b w &&
    Nat.beq (population (m x)) 4 &&
    Nat.beq (population (m y)) (population (m i)) && two m i a b u

theorem tied_sound {m : Table} {i x y a b w u : Vertex}
    (h : tied m i x y a b w u = true) : EqualEnds (Word m) i :=
  let ⟨h0,hw⟩ := Bool.and_eq_true_iff.mp h
  let ⟨rest,lo⟩ := Bool.and_eq_true_iff.mp h0
  let ⟨flags,four⟩ := Bool.and_eq_true_iff.mp rest
  let ⟨before,sq⟩ := Bool.and_eq_true_iff.mp flags
  let ⟨away,c⟩ := Bool.and_eq_true_iff.mp before
  have avoided : x ≠ i ∧ y ≠ i ∧ Word m i x = false ∧ Word m i y = false :=
    by simpa only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,testEdge,bit_iff,Word,and_assoc]
      using away
  have co := corners_ok c
  ⟨x,y,a,b,noSquare_ok sq co,co,avoided.1,avoided.2.1,avoided.2.2.1,avoided.2.2.2,
   (pop_degree m x).symm.trans (Nat.beq_eq.mp four),
   ((pop_degree m y).symm.trans (Nat.beq_eq.mp lo)).trans (pop_degree m i),
   (two_ok hw).wins⟩

end T22.Split.Layers
#print axioms T22.Split.Layers.tied_sound
