import T22.MomentTheta
import T22.LocalAngleModel
import T22.RankFraction

/-! Reuse a degree-ten approximation to prove both signed supports.
Before checking any Bernstein split, prove the identity of the
polynomial with the supplied model and support coefficients. -/
noncomputable section
namespace T22.Moment.Theta.Symbolic
open T22.Rank.Symbolic.Poly T22.Strong.Model CAP.Wsos Finset

def polys (X : Expr) : ℕ → Expr × Expr
  | 0 => (.lit 1,X)
  | n+1 =>
    let p := polys X n
    (p.2, Expr.lit 2 * X * p.2 - p.1)

theorem polys_eval (X : Expr) (x y z : ℝ) :
    ∀ n, (polys X n).1.value x y z = tV (X.value x y z) n ∧
      (polys X n).2.value x y z = tV (X.value x y z) (n+1)
  | 0 => by simp [polys,Expr.v_lit,tV]
  | n+1 =>
    let ⟨a,b⟩ := polys_eval X x y z n
    ⟨b,by simp only [polys,sub_value,Expr.v_mul,Expr.v_lit,Nat.cast_ofNat,a,b,tV]⟩

def term (c : ℤ) (i j k : ℕ) : Expr :=
  const c * (polys (.var 0) i).1 * (polys (.var 1) j).1 * (polys (.var 2) k).1

theorem term_eval (x y z : ℝ) (c : ℤ) (i j k : ℕ) :
    (term c i j k).value x y z = (c:ℝ) * tV x i * tV y j * tV z k := by
  simp only [term,Expr.v_mul,const_value,(polys_eval _ x y z _).1,Expr.v_var]
  rfl

def total (f : ℕ → Expr) : ℕ → Expr
  | 0 => .lit 0
  | n+1 => total f n + f n

theorem total_value (x y z : ℝ) (f : ℕ → Expr) : ∀ n,
    (total f n).value x y z = ∑ i ∈ range n, (f i).value x y z
  | 0 => by simp [total,Expr.v_lit]
  | n+1 => by rw [total,Expr.v_add,total_value _ _ _ _ n,sum_range_succ]

def tensor : Expr :=
  total (fun i => total (fun j => total (fun k => term (num i j k) i j k) 11) 11) 11

theorem tensor_value (x y z : ℝ) :
    tensor.value x y z = Strong.Model.poly x y z := by
  simp only [tensor,total_value,term_eval,Strong.Model.poly]

def row : List Term → Expr
  | [] => .lit 0
  | h::l => term h.num h.i h.j h.k + row l

theorem row_value (x y z : ℝ) : ∀ l,
    (row l).value x y z = 2^30 * value l x y z
  | [] => by simp [row,Expr.v_lit,value]
  | h::l =>
    have a := row_value x y z l
    by
      rw [row,Expr.v_add,term_eval,a]
      simp only [value,List.map_cons,List.sum_cons,Term.value]
      ring

def test (p : Bool) : Expr :=
  Expr.lit 1000000 * ((if p then tensor else -tensor) -
    Expr.lit (2^22) * row (if p then table1 else table0)) - Expr.lit (2*2^52)

theorem test_value (x y z : ℝ) (p : Bool) :
    (test p).value (unit x) (unit y) (unit z) =
      1000000*2^52 * (sign p * fit x y z - contact p x y z - 2/1000000) := by
  cases p <;> simp only [test, sub_value,Expr.v_mul,Expr.v_neg,Expr.v_lit,
    tensor_value,row_value,fit,contact,sign,show north = unit from by funext u; simp [north,unit,show (0.160:ℝ) = 0.16 by norm_num],Bool.false_eq_true,if_false,if_true,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  all_goals ring
