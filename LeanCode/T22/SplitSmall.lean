import T22.SplitGate
import Mathlib.Logic.Equiv.Fintype

/-! Represent a permutation by an abstract word with projection laws.
The implementation of the witness stays hidden from symbolic rewriting. -/
noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open T22.Rank.Labels CAP CAP.Enum
namespace T22.Split.Layers.Short

def Digest (p : Equiv.Perm Vertex) (w x : Nat) : Prop :=
  (∀ j : Vertex, digit x j = (p j).val) ∧ Nat.shiftRight x 110 = Nat.shiftRight w 110

theorem short_digit (q : ℕ) (j : Vertex) : digit q j = slot 5 q j.val :=
  Nat.and_comm 31 (q >>> (5*j.val))

theorem combine (p : Equiv.Perm Vertex) (w : Nat)
    (u : ℕ) (hu : u < 2^(5*22)) (hv : ∀ j : Vertex, slot 5 u j.val = (p j).val) :
    Digest p w (u + (w >>> 110) * 2^(5*22)) := by
  constructor
  · intro j
    rw [short_digit,slot_add_mul_lo 5 22 u (w >>> 110) j.val hu j.isLt]
    exact hv j
  · change (u + (w >>> 110) * 2^(5*22)) >>> (5*22) = _
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hu,Nat.zero_add]
    rfl

theorem pack (p : Equiv.Perm Vertex) (w : Nat) : ∃ x, Digest p w x := by
  let f (j : ℕ) := (p (vertex j)).val
  have small : ∀ j < 22, f j < 2^5 :=
    fun j _ => lt_trans (p (vertex j)).isLt (by decide)
  have e (j : Vertex) : slot 5 (packSum 5 22 f) j.val = (p j).val :=
    (slot_packSum 5 22 f small j.val j.isLt).trans
      (congrArg (fun y => (p y).val) (show vertex j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)))
  exact ⟨_,combine p w _ (packSum_lt 5 22 f small) e⟩

def code (p : Equiv.Perm Vertex) (w : Nat) := Classical.choose (pack p w)
theorem low (p : Equiv.Perm Vertex) (w : Nat) (j : Vertex) :
    digit (code p w) j = (p j).val := (Classical.choose_spec (pack p w)).1 j

theorem high (p : Equiv.Perm Vertex) (w : Nat) :
    Nat.shiftRight (code p w) 110 = Nat.shiftRight w 110 := (Classical.choose_spec (pack p w)).2

def extend (R : Ring) (p : Equiv.Perm Vertex) : Ring :=
  ⟨R.d,⟨code p R.order.fwd, code p.symm R.order.rev⟩,[]⟩

theorem eval_code (p : Equiv.Perm Vertex) (w : Nat) (j : Vertex) :
    applyCode (code p w) j = p j :=
  Fin.ext (by rw [applyCode,low];exact Nat.mod_eq_of_lt (p j).isLt)

theorem extended (R : Ring) (p : Equiv.Perm Vertex) :
    (extend R p).order.valid = true := by
  unfold Code.valid allV
  refine (allBelow_iff _ _).mpr ?_
  intro j _
  have h : ∀ v, (p v).val < 22 ∧ (p.symm v).val < 22 :=
      fun v => ⟨(p v).isLt,(p.symm v).isLt⟩
  simpa only [Code.fn,extend,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq,eval_code,
      low,p.symm_apply_apply,p.apply_symm_apply,and_true] using h (vertex j)

theorem prefix_ext (R : Ring) (p : Equiv.Perm Vertex) (k : ℕ) :
    pref (extend R p) k = pref R k :=
  congrArg (fun z => slot 22 z k) (high p R.order.fwd)

theorem tag_ext (R : Ring) (p : Equiv.Perm Vertex) (s r : ℕ) :
    tag (extend R p) s r = tag R s r :=
  congrArg (fun z => slot 26 z (address s r)) (high p.symm R.order.rev)

theorem payload_ext (R : Ring) (p : Equiv.Perm Vertex) (t : ℕ) :
    payload (extend R p) t = payload R t :=
  have eq : 132 + 22*R.d = 110+(22+22*R.d) := by omega
  have e (w : ℕ) : Nat.shiftRight w (132 + 22*R.d) =
      Nat.shiftRight (Nat.shiftRight w 110) (22+22*R.d) :=
    by rw [eq]; exact Nat.shiftRight_add w _ _
  congrArg (fun z => slot 220 z t)
    ((e (code p R.order.fwd)).trans ((congrArg (fun w => Nat.shiftRight w (22+22*R.d))
      (high p R.order.fwd)).trans (e _).symm))

end T22.Split.Layers.Short
