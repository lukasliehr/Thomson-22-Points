import T22.LocalAnglePotential
import T22.LocalAngleProof
namespace T22.Strong.Model
open Finset MvPolynomial CAP.Wsos
noncomputable section

def errorWord : ℕ := 0x800000001e8b16b9873bc4010000000113a511ae0bbc5f820000000a49ad403fb1ebad840000006319f07ef13ad618e8000003c42613b445e3d0d010000025191ac6c4a3948ca02000017358588fb2cbf18cd440000ed78a2cb8ed888b6c5c80009cd84b2b9182ef98c5190006d4ddf49f4bb51c0027820055291a860aca9b336ad6840648928a97e153972d384567fe859ea67011495972446b0fffd40c7c3360cfaf578fc19ffff5d16dd722bf516076e63ffffd05a3f07fd3ddfac4887ffffeac2beef7874eebca28fffffb8601a53e6bfe28c711ffffcff4703018ced1548b03fffdadff73b1250578094007ffdfc5f92f30e2afc36e710ffdcfb4b10230ea28173a639fb3a39bc278d7f195fc65f642a2e822c0853d58f4f23ad0
def err (i : ℕ) : ℤ := (CAP.slot 95 errorWord i : ℤ) - 2^94
def rhs {R : Type} [CommRing R] (x : R) :=
  ∑ i ∈ range 24, (err i : R) * tV x i
def profile {R : Type} [CommRing R] (x : R) :=
  (∑ i ∈ range 12, (fnum i : R) * tV x i) - 2^28
def scalar {R : Type} [CommRing R] (x : R) :=
  400 * 2^104 - 4*(73 - 32*x) * (profile x)^2

theorem probe : 400 * 2^104 - 4*(73 - 32*x0) *
    (sumZ (fun i => fnum i * tv x0 false i) 12 - 2^28)^2 =
    sumZ (fun i => err i * tv x0 false i) 24 :=
  by decide +kernel

theorem probe_eq : scalar x0 = rhs x0 :=
  by simpa only [scalar,profile,rhs,sumZ_eq,tv_eq,basis,Bool.false_eq_true,
    if_false,Int.cast_id] using probe

theorem err_ok : (sumN (fun i => (err (i+1)).natAbs) 23 : ℤ) ≤ err 0 :=
  by decide +kernel

theorem scalar_small : Good (scalar (X 0:Poly)) :=
  have b (j : ℕ) (hj : j ∈ range 12) :
      Bd ((fnum j:Poly)*tV (X 0) j) (2^56*3^11) 11 :=
    have hc : (fnum j).natAbs ≤ 2^56 := by
      have h' := CAP.slot_lt 56 fdata j
      unfold fnum
      omega
    have hu := mem_range.mp hj
    have he : Bd (fnum j:Poly) (fnum j).natAbs 0 :=
      (Bd.C (Int.abs_eq_natAbs _).le).congr
        (by simpa only [Int.cast_id] using map_intCast (C : ℤ →+* Poly) (fnum j))
    (he.mul (tV_bd' 0 j)).mono (Nat.mul_le_mul hc
      (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
  have bp : Bd (profile (X 0:Poly)) (2^78) 11 :=
    have c : Bd (2:Poly) 2 0 := by simpa using Bd.natCast 2
    ((Bd.sum_le _ _ _ _ b).sub ((c.pow 28).mono le_rfl (by decide))).mono (by decide) le_rfl
  have d : Bd (32:Poly) 32 0 := by simpa using Bd.natCast 32
  have a : Bd (73:Poly) 73 1 := by simpa using (Bd.natCast 73).mono le_rfl (by decide : 0 ≤ 1)
  have c : Bd (400:Poly) 400 0 := by simpa using Bd.natCast 400
  have e : Bd (2:Poly) 2 0 := by simpa using Bd.natCast 2
  have q := (b4.mul (a.sub (d.mul (Bd.X 0)))).mul (bp.pow 2)
  ((((c.mul (e.pow 104)).mono le_rfl (by decide : 0+0*104 ≤ 23))).sub q).mono (by decide) (by decide)

theorem rhs_small : Good (rhs (X 0:Poly)) :=
  have b (j : ℕ) (hj : j ∈ range 24) :
      Bd ((err j:Poly)*tV (X 0) j) (2^95*3^23) 23 :=
    have hc : (err j).natAbs ≤ 2^95 := by
      have h' := CAP.slot_lt 95 errorWord j
      unfold err
      omega
    have hu := mem_range.mp hj
    have he : Bd (err j:Poly) (err j).natAbs 0 :=
      (Bd.C (Int.abs_eq_natAbs _).le).congr
        (by simpa only [Int.cast_id] using map_intCast (C : ℤ →+* Poly) (err j))
    (he.mul (tV_bd' 0 j)).mono (Nat.mul_le_mul hc
      (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
  (Bd.sum_le _ _ _ _ b).mono (by decide) (by decide)

theorem scalar_eq (x : ℝ) : scalar x = rhs x :=
  have he : scalar (X 0:Poly) = rhs (X 0) :=
    lift_eq scalar_small rhs_small (by
      simpa only [scalar,profile,rhs,map_pow,map_sub,map_mul,map_sum,map_ofNat,map_intCast,
        map_tV,ev0] using! probe_eq)
  by simpa only [scalar,profile,rhs,map_pow,map_sub,map_mul,map_sum,map_ofNat,map_intCast,
       map_tV,sample0] using congrArg (sample x 0 0) he

theorem scalar_nonneg {u : ℝ} (hu : |u| ≤ 1) : 0 ≤ scalar u :=
  have h (i : ℕ) :
      -((err (i+1)).natAbs:ℝ) ≤ (err (i+1):ℝ)*tV u (i+1) :=
    have he : |(err (i+1):ℝ)*tV u (i+1)| ≤ |(err (i+1):ℝ)| :=
      (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (abs_tV_le hu (i+1))
        (abs_nonneg _)).trans_eq (mul_one _))
    by simpa using (abs_le.mp he).1
  have ha : ∑ i ∈ range 23, ((err (i+1)).natAbs:ℝ) ≤ (err 0:ℝ) :=
    have H := err_ok
    by rw [sumN_eq] at H; simpa only [Int.cast_natCast,Nat.cast_sum,Int.cast_sum] using! (Int.cast_le (R := ℝ)).mpr H
  have hb := sum_le_sum (s := range 23) (fun i _ => h i)
  by
    rw [scalar_eq,rhs,sum_range_succ',tV,mul_one]
    rw [sum_neg_distrib] at hb
    linarith only [ha,hb]

theorem unit_le {x : ℝ} (hx : x ∈ Set.Icc (0.475:ℝ) 0.795) :
    |unit x| ≤ 1 := by
  rw [unit,abs_le,le_div_iff₀ (by norm_num),div_le_iff₀ (by norm_num)]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem lower : Lower :=
  fun x hx =>
    let u := unit x
    have hs := scalar_nonneg (unit_le hx)
    have he : 73 - 32*u = 100*(2-2*x) := by unfold u unit; ring
    have hp : 0 < 2 - 2*x := by linarith only [hx.2]
    have hq := Real.sqrt_pos.mpr hp
    have hv : estimate x - 1/2^24 = profile u / 2^52 := by
      unfold estimate profile u
      ring
    have hz : (profile u / 2^52 * Real.sqrt (2-2*x))^2 ≤ (1:ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt hp.le]
      change 0 ≤ 400*2^104 - 4*(73-32*u)*(profile u)^2 at hs
      rw [he] at hs
      linarith only [hs]
    by rw [hv,← one_div,le_div_iff₀ hq]; exact le_of_sq_le_sq hz zero_le_one

end
end T22.Strong.Model
