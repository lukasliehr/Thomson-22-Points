import T22.ParamTensorPrice

/-! The expanded signed word is the evaluation of the entire original
panel at powers of 2^64, before any lane is read. -/
noncomputable section
namespace T22.Price.Chart.Tri.Patch
open CAP Finset
open Batch (seq scalar seq_eq seq_const seq_add seq_mul seq_sum seq_decode exact_dot dot dot_eq)
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16000

theorem selectors : ∀ (a : Direction) (r : Input),
    selector a r < 2^(64*216) ∧
      ∀ j : Fin 216, slot 64 (selector a r) j.val = if pos a j.val = r then 1 else 0 :=
  by decide +kernel

theorem selector_eq (a : Direction) (r : Input) :
    (selector a r : ℤ) = seq 216 (fun j => if pos a j = r then 1 else 0) := by
  rw [← seq_decode (selectors a r).1]
  apply seq_eq
  intro j hj
  rw [(selectors a r).2 ⟨j,hj⟩]
  simp

theorem axis_eq (a : Direction) (v : Vec) (j : ℕ) :
    axis a v j = seq 216 (fun i => scalar v (6*j+(pos a i).val)) := by
  have he (r : Input) :
      scalar v (Nat.add (Nat.mul 6 j) r.val) * (selector a r:ℤ) =
        seq 216 (fun i => scalar v (6*j+r.val) * (if pos a i = r then 1 else 0)) := by
    rw [selector_eq,seq_mul]
    rfl
  simp only [axis,Lanes.add_spec,he,← seq_sum]
  apply seq_eq
  intro i _
  simp [mul_ite]

def flatten (f : Tensor ℤ) (n : ℕ) := f (pos 0 n) (pos 1 n) (pos 2 n)

theorem position (a b c : Input) :
    pos 0 (36*a.val+6*b.val+c.val) = a ∧
    pos 1 (36*a.val+6*b.val+c.val) = b ∧
    pos 2 (36*a.val+6*b.val+c.val) = c := by
  norm_num [pos,stride,Fin.ext_iff]
  omega

theorem locate (n : ℕ) (h : n < 216) :
    36*(pos 0 n).val+6*(pos 1 n).val+(pos 2 n).val = n := by
  norm_num [pos,stride]
  omega

theorem word_eq (w : Bool) (g : Weight) (i j k : ℕ) :
    word w g i j k = seq 216 (flatten (panel g w i j k)) := by
  have h (r : Index) : Fit.column w i j k r < 2^(64*216) := slot_lt _ _ _
  rw [word,axis_eq,axis_eq,axis_eq,exact_dot _ h,← seq_const,← seq_add,← seq_add,← seq_add,← seq_add]
  apply seq_eq
  intro n hn
  simp only [flatten,panel,terms,first,second,third,Edge.column,scalar,dot_eq,Fit.tensor,locate n hn]

end T22.Price.Chart.Tri.Patch
