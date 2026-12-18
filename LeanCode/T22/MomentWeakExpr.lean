import T22.MomentAngleExpr
import T22.LocalWeakModel

/-! Sparse power change for the weak-face angle supports. Contract
the first axis before multiplying by the second, and the second before
the third. At the Kronecker point this keeps the largest words out
of the inner loop. -/
noncomputable section
namespace T22.Moment.Theta.Inserted
open T22.Rank.Symbolic.Poly Symbolic CAP.Wsos Finset

def basis (j : Fin 3) (i : ℕ) : Expr := (polys (.var j) i).1

def model (p : Bool) : Expr :=
  total (fun k => total (fun j => total (fun i =>
    const (Weak.Model.num p i j k) * basis 0 i) 17 * basis 1 j) 17 * basis 2 k) 17

theorem model_value (p : Bool) (x y z : ℝ) :
    (model p).value x y z = Weak.Model.poly p x y z := by
  simp only [model,total_value,Expr.v_mul,const_value,basis,(polys_eval _ x y z _).1,
    Expr.v_var,Weak.Model.poly,sum_mul]
  exact (sum_congr rfl fun _ _ => sum_comm).trans
    (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm))

def target (p q : Bool) : List Term :=
  if p then (if q then table5 else table4) else (if q then table3 else table2)

def price (p q : Bool) (x y z : ℝ) :=
  value (target p q) (weak x) (rim y) (rim z)

def expr (p q : Bool) : Expr :=
  Expr.lit 4000000 * ((if q then model p else -model p) -
    Expr.lit (2^22) * row (target p q)) - Expr.lit (2^52)

theorem expr_val (p q : Bool) (x y z : ℝ) :
    (expr p q).value (weak x) (rim y) (rim z) =
      4000000*2^52 * (sign q * Weak.Model.fit p x y z - price p q x y z - 1/4000000) := by
  cases q <;> simp only [expr, sub_value,Expr.v_mul,Expr.v_neg,Expr.v_lit,
    model_value,row_value,Weak.Model.fit,price,sign,Bool.false_eq_true,if_false,if_true,
    Nat.cast_pow,Nat.cast_ofNat] <;> ring

def params : CAP.Bernstein.Params := ⟨16,224,76,0,2^160,0,2,1,1,0,2,1,1,0,2,1,1⟩

end T22.Moment.Theta.Inserted
