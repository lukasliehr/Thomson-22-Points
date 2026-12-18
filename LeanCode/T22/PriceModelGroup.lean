import T22.PriceModelPlan

/-! Averaging groups are finite lists of actual mesh symmetries.
Closure under multiplication is unnecessary for the lower bound.
Each map has an explicit inverse and preserves the marked classes. -/
noncomputable section
namespace T22.Price.Wide
open Finset Census Rank.Labels CAP CAP.Enum
open scoped RealInnerProductSpace

structure Code where
  bits : ℕ
  len : ℕ
  perms : ℕ

namespace Code

def atIndex (x : Code) (k : ℕ) (i : Vertex) := vertex (slot 5 x.perms (44*k+i.val))
def undo (x : Code) (k : ℕ) (i : Vertex) := vertex (slot 5 x.perms (44*k+22+i.val))

def test (x : Code) (q : ℕ) (a : Protect) (k : ℕ) :=
  let t := x.atIndex k
  let u := x.undo k
  allV (fun i => Nat.beq (u (t i)).val i.val && Nat.beq (t (u i)).val i.val) &&
  allPairs (fun i j => edge q i j == edge q (t i) (t j) && (!a i j || a (t i) (t j)))

def approved (x : Code) (q : ℕ) (a : Protect) :=
  Nat.blt 0 x.len && allBelow (x.test q a) x.len

variable {q : ℕ} {a : Protect} {x : Code}

theorem single (h : x.approved q a = true) (k : Fin x.len) : x.test q a k = true :=
  (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp h).2 k k.isLt

def perm (h : x.approved q a = true) (k : Fin x.len) : Equiv.Perm Vertex where
  toFun := x.atIndex k
  invFun := x.undo k
  left_inv i := Fin.ext (Nat.beq_eq.mp (Bool.and_eq_true_iff.mp
    (allV_sound (Bool.and_eq_true_iff.mp (single h k)).1 i)).1)
  right_inv i := Fin.ext (Nat.beq_eq.mp (Bool.and_eq_true_iff.mp
    (allV_sound (Bool.and_eq_true_iff.mp (single h k)).1 i)).2)

theorem ok (h : x.approved q a = true) (k : Fin x.len) : Stable q a (perm h k) :=
  have rule (i j) := Bool.and_eq_true_iff.mp
    (allPairs_sound (Bool.and_eq_true_iff.mp (single h k)).2 i j)
  ⟨fun i j => eq_of_beq (rule i j).1,
   fun i j e => (Bool.or_eq_true _ _ |>.mp (rule i j).2).resolve_left
      (fun r => Bool.false_ne_true (((Bool.not_eq_true' _).mp r).symm.trans e))⟩

def plan (h : x.approved q a = true) (t : Moment.Marked.Table q) : Plan q a where
  samples := ⟨x.len,Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1,perm h⟩
  stable := ok h
  bits := x.bits
  degree := 19
  t := t

def Match (r : Sums.Budget) (w : ℕ) (active : Config → Prop)
    (h : x.approved q a = true) :=
  ∃ t : Moment.Marked.Table q, Sums.Fits r ((plan h t).sheet w) ∧
    ∀ Y, Moment.Marked.Context Y q → active Y → Identity r w (plan h t) Y

theorem solve {r : Sums.Budget} {w : ℕ} {active : Config → Prop}
    {h : x.approved q a = true} (e : Match r w active h) : Comparison r q w a active :=
  let ⟨t,ht,hd⟩ := e
  ⟨plan h t,ht,hd⟩

end Code
end T22.Price.Wide
