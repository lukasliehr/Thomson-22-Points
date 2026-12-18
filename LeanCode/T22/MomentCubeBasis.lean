import T22.MomentCubeCert
import T22.MomentAngleExpr
import T22.LocalAnglePotential
import T22.LocalStrongSound

noncomputable section
namespace T22.Moment.Cube
open T22.Rank.Symbolic.Poly T22.Strong.Model T22.Moment.Theta.Symbolic
open CAP.Wsos Finset

def M : ℕ := 2^52*5^14
def N : ℕ := 2^25*5^14

def angleE (a b c : Fin 3) : Expr :=
  total (fun i => total (fun j => total (fun k =>
    const (num i j k) * (polys (.var a) i).1 * (polys (.var b) j).1 *
      (polys (.var c) k).1) 11) 11) 11

def potE (a : Fin 3) : Expr :=
  total (fun i => const (fnum i) * (polys (.var a) i).1) 12

theorem angleE_val (a b c : Fin 3) (x y z : ℝ) :
    (angleE a b c).value x y z =
      Strong.Model.poly (![x,y,z] a) (![x,y,z] b) (![x,y,z] c) := by
  simp only [angleE,total_value, Strong.Model.poly,Expr.v_mul,const_value,(polys_eval _ x y z _).1,
    Expr.v_var]

theorem potE_val (a : Fin 3) (x y z : ℝ) :
    (potE a).value x y z = ∑ i ∈ range 12, (fnum i:ℝ) * tV (![x,y,z] a) i := by
  simp only [potE,total_value,Expr.v_mul,const_value,(polys_eval _ x y z _).1,Expr.v_var]

def legE (a : Fin 3) : ℕ → Expr
  | 0 => Rank.Symbolic.Poly.poly (.var a) [130048000000000000, 32768000000000000]
  | 1 => Rank.Symbolic.Poly.poly (.var a) [21470720000000000, 62423040000000000, 7864320000000000]
  | 2 => Rank.Symbolic.Poly.poly (.var a) [-63975488000000000, 49944576000000000, 24969216000000000, 2097152000000000]
  | 3 => Rank.Symbolic.Poly.poly (.var a) [-87195801040000000, -9229506560000000, 35833282560000000, 9321840640000000, 587202560000000]
  | 4 => Rank.Symbolic.Poly.poly (.var a) [-48484410188720000, -75617377497600000, 18323971276800000, 19297127628800000, 3355862630400000, 169114337280000]
  | 5 => Rank.Symbolic.Poly.poly (.var a) [16219233338631800, -94562068492147200, -30710009637888000, 20071903789056000, 9077938716672000, 1181263645900800, 49606872268800]
  | 6 => Rank.Symbolic.Poly.poly (.var a) [60685176048960787, -41881372153245856, -80020579955033088, -1995145720135680, 13793252600709120, 3945536843415552, 409504730578944, 14740327759872]
  | _ => .lit 0

def column (a b c : Fin 3) : ℕ → Expr
  | 0 => angleE a b c
  | 1 => potE a
  | 9 => (polys (.var a) 1).1
  | 10 => (polys (.var a) 2).1
  | 11 => (polys (.var a) 3).1
  | j => legE a (j-2)

set_option maxHeartbeats 1500000 in
theorem legE_val (a : Fin 3) (x y z t : ℝ)
    (h : ![x,y,z] a = Strong.Model.unit t) (k : Fin 7) :
    (legE a k.val).value x y z = (N:ℝ) * Rank.leg (k.val+1) t := by
  fin_cases k <;>
    norm_num [legE, Rank.Symbolic.Poly.poly, Expr.v_add, Expr.v_mul, Expr.v_lit, const_value,
      Expr.v_var, h, Strong.Model.unit, Rank.leg, qV, qPair, Nat.factorial,N]
  all_goals ring

end T22.Moment.Cube
