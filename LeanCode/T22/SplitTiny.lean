import T22.SplitSmall
import Mathlib.Logic.Equiv.Fintype

/-! Verify a link using only its active positions. Every other
label can be added using the permutation extension theorem. -/
noncomputable section
open T22.Rank.Labels CAP CAP.Enum
namespace T22.Split.Layers.Short

def shorter (q n : ℕ) (i : Vertex) (R : Ring) :=
  let m := matrix q
  let f := R.order.fwd
  let d := R.d
  Nat.ble 4 d && Nat.blt d n && Nat.beq (pref R 0) 0 &&
    Nat.beq (pref R d) (slot 22 m i.val) &&
    allBelow (fun j =>
      let z := val f j
      Nat.blt z 22 &&
      Nat.beq (val R.order.rev z) j &&
      Nat.beq (bit m (Nat.add (Nat.mul 22 z) (val f (Nat.mod (Nat.succ j) d)))) 1 &&
      Nat.beq (pref R (Nat.succ j)) (Nat.lor (pref R j) (Nat.shiftLeft 1 z))) d

variable {q n : ℕ} {i : Vertex} {R : Ring} {p : Equiv.Perm Vertex}

def Agrees (R : Ring) (p : Equiv.Perm Vertex) :=
  ∀ j < R.d, p (vertex j) = R.order.fn (vertex j)

theorem shorter_sound (hq : layout q = true) (hn : n < 22) (h : shorter q n i R = true) :
    ∃ p : Equiv.Perm Vertex, Agrees R p ∧ cycles q n i (extend R p) = true ∧
      prefixOK (extend R p) = true :=
  let ⟨a,tests⟩ := Bool.and_eq_true_iff.mp h
  let ⟨b,maskEq⟩ := Bool.and_eq_true_iff.mp a
  let ⟨c,zero⟩ := Bool.and_eq_true_iff.mp b
  let ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp c
  have hd := (Nat.blt_eq.mp hi).trans hn
  have test (j : ℕ) (hj : j < R.d) := (allBelow_iff _ _).mp tests j hj
  have ok (j : ℕ) (hj : j < R.d) : val R.order.fwd j < 22 :=
    Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (test j hj)).1).1).1
  have e (j : ℕ) (hj : j < R.d) :
      (R.order.fn (vertex j)).val = val R.order.fwd j :=
    have hj' : (vertex j).val = j := Nat.mod_eq_of_lt (hj.trans hd)
    (show (val R.order.fwd (vertex j).val) % 22 = val R.order.fwd j by
      rw [hj',Nat.mod_eq_of_lt (ok j hj)])
  let core : Fin R.d → Vertex := fun j => vertex j.val
  let images : Fin R.d → Vertex := fun j => R.order.fn (core j)
  have hv (j : Fin R.d) : (core j).val = j.val := Nat.mod_eq_of_lt (j.isLt.trans hd)
  have back (j : Fin R.d) : val R.order.rev (images j).val = j.val := by
    rw [show (images j).val = val R.order.fwd j.val from e _ j.isLt]
    exact Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (test j.val j.isLt)).1).1).2
  have hs : Function.Injective core := fun x y h =>
    Fin.ext ((hv x).symm.trans ((congrArg Fin.val h).trans (hv y)))
  have ht : Function.Injective images := fun x y h =>
    Fin.ext ((back x).symm.trans ((congrArg (fun v : Vertex => val R.order.rev v.val) h).trans
      (back y)))
  let ⟨g,hg⟩ := Equiv.Perm.exists_extending_pair core images hs ht
  have agree : Agrees R g := fun j hj => hg ⟨j,hj⟩
  have fe (j : ℕ) (hj : j < R.d) : (g (vertex j)).val = val R.order.fwd j :=
    (congrArg Fin.val (agree j hj)).trans (e _ hj)
  have preMask : prefixOK (extend R g) = true :=
    Bool.and_eq_true_iff.mpr
      ⟨by simpa only [prefix_ext] using zero,
       (allBelow_iff _ _).mpr fun j hj => by
          simpa only [prefix_ext,show (extend R g).order.fwd = code g R.order.fwd from rfl,
            low,fe j hj] using (Bool.and_eq_true_iff.mp (test j hj)).2⟩
  have ord (j : Vertex) : edge q i ((extend R g).order.fn j) = Nat.blt j.val R.d :=
    have ring : (extend R g).order.fn j = g j := eval_code _ _ _
    have posj : pos (extend R g) (g j) = j.val :=
      congrArg Fin.val ((eval_code g.symm R.order.rev _).trans (g.symm_apply_apply j))
    calc
      _ = (slot 22 (matrix q) i.val).testBit (g j).val :=
        (congrArg (edge q i) ring).trans ((slot_bit _ i (g j)).trans (layout_bit hq _ _)).symm
      _ = (pref (extend R g) R.d).testBit (g j).val :=
        congrArg (fun x : ℕ => Nat.testBit x (g j).val)
          ((prefix_ext _ _ _).trans (Nat.eq_of_beq_eq_true maskEq)).symm
      _ = _ := (prefix_bit preMask (extended _ _) hd _ _ le_rfl).trans
        (congrArg (fun j => Nat.blt j R.d) posj)
  have succ (j : ℕ) (hj : j < R.d) :
      edge q ((extend R g).order.fn (vertex j))
        ((extend R g).order.fn (vertex ((j+1)%R.d))) = true :=
    have hl := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (test j hj)).1).2
    by
      rw [← layout_bit hq,show (extend R g).order.fn = g from funext fun k => eval_code _ _ _,
        fe j hj,fe _ (Nat.mod_lt _ (by omega)),← bit_iff]
      exact hl
  ⟨g,agree,
   Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨extended _ _,lo⟩,hi⟩,
      (allBelow_iff _ _).mpr (fun _ _ => beq_iff_eq.mpr (ord _))⟩,
    (allBelow_iff _ _).mpr fun j hj => succ j hj⟩,preMask⟩

end T22.Split.Layers.Short
