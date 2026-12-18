import T22.MomentCubeEval
import T22.MomentCubeKernel

noncomputable section
namespace T22.Moment.Cube
open Strong Packed.Fast Rank.Labels CAP.Wsos Rank Finset

theorem eval7 {a : Fin 7 → Tile} {x y z : ℝ} {v : Fin 7 → ℝ}
    (h : ∀ k, (a k).eval x y z (v k)) : (plus7 a).eval x y z (∑ k, v k) :=
  have e : ∑ k, v k = v 0 + (v 1 + (v 2 + (v 3 + (v 4 + (v 5 + v 6))))) :=
    by simp [Fin.sum_univ_succ]
  e.symm ▸ (h 0).add ((h 1).add ((h 2).add ((h 3).add ((h 4).add ((h 5).add (h 6))))))

theorem flip_cast (q : ℕ) (i j k : Label) : (flip q i j k : ℝ) = Strong.sign q i j k :=
  let v := fun t => if face q i j (vertex t) then
      (if t < k.val then 1 else if k.val < t then -1 else 0 : ℤ) else 0
  have e (n : ℕ) :
      ((Nat.rec (motive := fun _ => ℤ) 0 (fun t s =>
        if face q i j (vertex t) then
          s + if t < k.val then 1 else if k.val < t then -1 else 0
        else s) n : ℤ):ℝ) = ∑ t : Fin n, (v t.val:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ← ih, v]
      cases he : face q i j (vertex n) <;> simp
  by
    simp only [flip, e, Strong.sign]
    simp only [v,show ∀ t : Fin 22, vertex t.val = t from
      fun t => Fin.ext (Nat.mod_eq_of_lt t.isLt), Strong.orient, Fin.lt_def,
      Int.cast_ite,Int.cast_one,Int.cast_neg,Int.cast_zero]

variable {a : Fin 3} {x y z t s r : ℝ}

theorem harmonic_eval (h : Args a x y z t s r) (L : Leaf) (i j : Label) :
    (harmonic (angular.G L.factors) a i j).eval x y z (-(M:ℝ) * L.zonal i j t) :=
  have e (k : Fin 7) :
      ((bank a (k.val+2)).zsmul (-(gram (angular.G L.factors) i j k)*2^27)).eval x y z
        (-(M:ℝ) * ((G L i j k:ℝ)*leg (k.val+1) t)) :=
    have eg : gram (angular.G L.factors) i j k = G L i j k := rfl
    have eq : (((-(gram (angular.G L.factors) i j k)*2^27):ℤ):ℝ) *
         ((N:ℝ)*leg (k.val+1) t) = -(M:ℝ) * ((G L i j k:ℝ)*leg (k.val+1) t) := by
      rw [eg]
      norm_num [M,N]
      ring
    eq ▸ (leg_eval h k).zsmul _
  by simpa only [← mul_sum,zone] using! eval7 e

theorem transfers_eval (h : Args a x y z t s r) (L : Leaf) (i j : Label) :
    (transfers a (share L (min i j) (max i j))).eval x y z (L.share i j t) :=
  let B := share L (min i j) (max i j)
  have eq : (B 0:ℝ)*tV (Model.unit t) 1 + ((B 1:ℝ)*tV (Model.unit t) 2 +
      (B 2:ℝ)*tV (Model.unit t) 3) = L.share i j t := by
    simp only [B, share,liftInt,Int.cast_sub,Int.cast_natCast,Leaf.share,Model.unit,tV]
    norm_num
    ring
  eq ▸ ((share_eval h 0).zsmul (B 0)).add
    (((share_eval h 1).zsmul (B 1)).add ((share_eval h 2).zsmul (B 2)))

theorem correction_cast (L : Leaf) (i j k : Label) :
    (correction (credit L i j) (priceA L k) : ℝ) =
      -(M:ℝ) * (L.credit i j / 2^27 + 32 + |L.mulAngle k| * (2 / 1000000)) := by
  have eq : (priceA L k : ℝ) = L.mulAngle k := by
    norm_num [priceA,liftInt,Leaf.mulAngle]
  have e : (credit L i j : ℝ) = L.credit i j := by
    norm_num [credit,liftInt,Leaf.credit]
  have ab : ((priceA L k).natAbs:ℝ) = |L.mulAngle k| := by
    rw [← eq]
    norm_cast
    rw [← Int.natCast_natAbs,Int.cast_natCast]
  simp only [correction,Int.cast_neg,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
    Int.cast_ofNat,ab,e]
  norm_num [M,N]
  ring

end T22.Moment.Cube
