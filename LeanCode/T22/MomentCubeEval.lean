import T22.MomentCubeData
import T22.LocalStrongGroup

/-! Recovery of the three cyclic orderings of the common basis.
Use the polynomial only for identity checking and retain the packed
Bernstein coefficient word for each evaluation. -/
noncomputable section
namespace T22.Moment.Cube
open T22.Rank.Symbolic.Poly Strong Packed.Fast Finset CAP.Wsos

theorem bank_eval (a : Fin 3) (k : ℕ) (hk : k < 12) (x y z : ℝ) :
    (bank a k).eval x y z ((column a (a+1) (a+2) k).value x y z) :=
  let ⟨d,h⟩ := checked a ⟨k,hk⟩
  let ⟨he,hp⟩ := (Bool.and_eq_true _ _).mp h
  have eq : (column a (a+1) (a+2) k).value x y z = CAP.Bernstein.pEval params d x y z :=
    (check_sound he x y z).trans (by rw [Nat.cast_one,one_mul])
  eq.symm ▸ check_eval hp x y z

structure Args (a : Fin 3) (x y z t s r : ℝ) : Prop where
  i : ![x,y,z] a = Model.unit t
  j : ![x,y,z] (a+1) = Model.unit s
  k : ![x,y,z] (a+2) = Model.unit r

variable {a : Fin 3} {x y z t s r : ℝ}

theorem angle_eval (h : Args a x y z t s r) :
    (bank a 0).eval x y z (2^52 * Model.fit t s r) :=
  have e : (column a (a+1) (a+2) 0).value x y z = 2^52 * Model.fit t s r :=
    by rw [column,angleE_val,h.i,h.j,h.k,Model.fit,mul_div_cancel₀ _ (by norm_num)]
  e ▸ bank_eval a 0 (by decide) x y z

theorem potential_eval (h : Args a x y z t s r) :
    (bank a 1).eval x y z (2^52 * Model.estimate t) :=
  have e : (column a (a+1) (a+2) 1).value x y z = 2^52 * Model.estimate t :=
    by rw [column,potE_val,h.i,Model.estimate,mul_div_cancel₀ _ (by norm_num)]
  e ▸ bank_eval a 1 (by decide) x y z

theorem leg_eval (h : Args a x y z t s r) (k : Fin 7) :
    (bank a (k.val+2)).eval x y z ((N:ℝ) * Rank.leg (k.val+1) t) :=
  have e : column a (a+1) (a+2) (k.val+2) = legE a k.val := by fin_cases k <;> rfl
  have p := bank_eval a (k.val+2) (by omega) x y z
  by rw [e,legE_val _ _ _ _ _ h.i] at p; exact p

theorem share_eval (h : Args a x y z t s r) (k : Fin 3) :
    (bank a (k.val+9)).eval x y z (tV (Model.unit t) (k.val+1)) :=
  have e : column a (a+1) (a+2) (k.val+9) =
      (Theta.Symbolic.polys (.var a) (k.val+1)).1 := by fin_cases k <;> rfl
  have p := bank_eval a (k.val+9) (by omega) x y z
  by rw [e,(Theta.Symbolic.polys_eval _ _ _ _ _).1,Expr.v_var,h.i] at p; exact p

def G (L : Leaf) (i j : Rank.Label) (k : Fin 7) : ℤ :=
  (angular.atPair L.factors i j k : ℤ) - 34359738368

theorem zone (L : Leaf) (i j : Rank.Label) (t : ℝ) :
    (∑ k : Fin 7, (G L i j k:ℝ) * Rank.leg (k.val+1) t) = L.zonal i j t :=
  let F := angular.factors L.factors
  have e (k : Fin 7) (r : Fin (angular.width k)) (i : Rank.Label) :
      (F.row k r i : ℝ) = L.factor (linear ⟨k,r⟩) i := by
    simp only [F,Bank.factors, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
      Leaf.factor,unpackF,linear,address,Nat.add_eq,Nat.mul_eq]
  have hx (k : Fin 7) : G L i j k = Rank.gram F k i j :=
    sub_eq_iff_eq_add'.mpr (angular.atPair_cast _ _ _ _)
  by
    rw [Leaf.zonal,split61]
    simp only [hx,Rank.gram,Int.cast_sum,Int.cast_mul,sum_mul,← e,order_at]
    rfl

end T22.Moment.Cube
