import T22.RefStrongPatchData
import T22.MomentAngleFit
import T22.LocalAngleAccurate

/-! Each signed correction is proved by comparison with the same
order-ten approximation, independently of any graph and dual weight. -/
noncomputable section
namespace T22.Labelled.Seal
open T22.Moment.Theta T22.Moment.Theta.Symbolic T22.Strong.Model
open T22.Rank.Symbolic.Poly CAP.Bernstein

namespace Support

def expand (c : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s =>
    Nat.add (CAP.slot 72 c (1330-i)) (Nat.shiftLeft s 192)) 1331

def gap (p : Bool) (l : List Moment.Theta.Term) : Expr :=
  Expr.lit 1000000 * ((if p then Moment.Theta.Symbolic.tensor else -Moment.Theta.Symbolic.tensor) -
    Expr.lit (2^22) * row l) - Expr.lit (2*2^52)

theorem gap_value (x y z : ℝ) (p : Bool) (l : List Moment.Theta.Term) :
    (gap p l).value (unit x) (unit y) (unit z) =
      1000000*2^52 * (sign p * fit x y z - value l (Moment.Theta.north x) (Moment.Theta.north y) (Moment.Theta.north z) - 2/1000000) := by
  cases p <;> simp only [gap, sub_value,Expr.v_mul,Expr.v_neg,Expr.v_lit,
    tensor_value,row_value,fit,sign,show Moment.Theta.north = unit from by funext u; simp [Moment.Theta.north,unit,show (0.160:ℝ) = 0.16 by norm_num],Bool.false_eq_true,if_false,if_true,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  all_goals ring

theorem support {d : ℕ} {t : Tree} {p : Bool} {l : List Moment.Theta.Term}
    (hb : CAP.Bernstein.check params d t = true)
    (hm : T22.Rank.Symbolic.Poly.check params d 1 (gap p l) = true)
    (w : ℕ) : Patch.sound ⟨p,w,l⟩ := by
  intro x y z hx hy hz
  have hp := (CAP.Bernstein.check_sound params d t hb (unit x) (unit y) (unit z)
    (bounds hx).1 (bounds hx).2 (bounds hy).1 (bounds hy).2 (bounds hz).1 (bounds hz).2).1
  have he := T22.Rank.Symbolic.Poly.check_sound hm (unit x) (unit y) (unit z)
  rw [gap_value, Nat.cast_one, one_mul] at he
  have err := abs_le.mp (accurate x hx y hy z hz)
  change value l (Moment.Theta.north x) (Moment.Theta.north y) (Moment.Theta.north z) ≤ sign p * Strong.angle x y z
  cases p <;> norm_num [sign] at he ⊢ <;> linarith only [he,hp,err.1,err.2]

end Support
end T22.Labelled.Seal
