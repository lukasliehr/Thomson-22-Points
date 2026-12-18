import T22.LocalWeakBounds

/-! Connect both low-degree output tensors to the larger differential
models by one checked identity per output. -/
namespace T22.Weak.Model
open T22.Strong.Model MvPolynomial Finset CAP.Wsos
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]

def raw (p : Bool) (x y z : R) :=
  ∑ i ∈ range 17, ∑ j ∈ range 17, ∑ k ∈ range 17,
    (num p i j k:R) * tV x i * tV y j * tV z k

def direct (p : Bool) :=
  evalRow (3025*w) false (fun k =>
    evalRow (55*w) false (fun j =>
      evalRow w false (fun i => num p i j k) 17) 17) 17

theorem direct_eq (p : Bool) : direct p = raw p xk yk zk := by
  have ex : xk = 2^w := by rw [xk,Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat]
  have ey : yk = 2^(55*w) := by rw [yk,Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat]
  have ez : zk = 2^(3025*w) := by rw [zk,Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat]
  simp only [direct,raw,eval_eq _ _ _ _ ex,eval_eq _ _ _ _ ey,eval_eq _ _ _ _ ez,
    basis,Bool.false_eq_true,if_false,sum_mul,Int.cast_id]
  rw [sum_comm]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

private theorem bd_int (c : ℤ) : Bd (c:Poly) c.natAbs 0 :=
  (Bd.C (Int.abs_eq_natAbs c).le).congr
    (by simpa only [Int.cast_id] using map_intCast (C : ℤ →+* Poly) c)

theorem bd_table (p : Bool) : Small (raw p (X 0) (X 1) (X 2)) :=
  have hp : Bd (raw p (X 0:Poly) (X 1) (X 2))
      ((range 17).card * ((range 17).card * ((range 17).card * (2^56 * 3^48)))) 51 := by
    refine Bd.sum_le _ _ _ _ fun i hi => Bd.sum_le _ _ _ _ fun j hj =>
      Bd.sum_le _ _ _ _ fun k hk => ?_
    simp only [mem_range] at hi hj hk
    have hc : (num p i j k).natAbs ≤ 2^56 := by
      have hu := CAP.slot_lt 56 (if p then data1 else data0) (289*i+17*j+k)
      unfold num
      omega
    have hb := (((bd_int (num p i j k)).mul (tV_bd' 0 i)).mul (tV_bd' 1 j)).mul (tV_bd' 2 k)
    refine hb.mono ?_ (by omega)
    rw [mul_assoc,mul_assoc,← pow_add,← pow_add]
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide) (by omega))
  hp.mono (by simp) le_rfl

theorem map_table (f : R →+* S) (p : Bool) (x y z : R) :
    f (raw p x y z) = raw p (f x) (f y) (f z) :=
  by simp only [raw,map_sum,map_mul,map_tV,map_intCast]

theorem lift_table (p : Bool) : ev frame (raw p (X 0:Poly) (X 1) (X 2)) = direct p :=
  by rw [map_table,direct_eq,at_x,at_y,at_z]

theorem map_rs (f : R →+* S) (a x y z u v : R) :
    f (rs a x y z u v) = rs (f a) (f x) (f y) (f z) (f u) (f v) := by
  simp [rs,ds,map_ofNat]

theorem map_ax (f : R →+* S) (x : R) : f (ax x) = ax (f x) := by simp [ax,map_ofNat]
theorem map_ay (f : R →+* S) (x : R) : f (ay x) = ay (f x) := by simp [ay,map_ofNat]

theorem map_xs (f : R →+* S) (a u v : R) :
    f (xs a u v) = xs (f a) (f u) (f v) := by simp [xs,map_ofNat]

theorem map_ys (f : R →+* S) (a x y z u v : R) :
    f (ys a x y z u v) = ys (f a) (f x) (f y) (f z) (f u) (f v) := by simp [ys,map_ofNat]

end
end T22.Weak.Model
