import T22.MomentCubeWeights

/-! The angle tolerance is paid once for each magnitude of
the angle multiplier, and the Coulomb charge is rounded down. -/
noncomputable section
namespace T22.Moment.Cube
open Strong Rank Packed.Fast

def approx (L : Leaf) (q : ℕ) (i j k : Label) (x y z : ℝ) :=
  2^29 * (Model.estimate x - 1/2^24) - L.zonal (min i j) (max i j) x -
    L.credit (min i j) (max i j) / 2^27 + Strong.sign q i j k * L.share i j x +
    (L.mulAngle k * Model.fit x y z - |L.mulAngle k| * (2/1000000))

variable {a : Fin 3} {x y z t s r : ℝ}

theorem side_eval (h : Args a x y z t s r)
    (L : Leaf) (q : ℕ) (i j k : Label) :
    (side L q (angular.G L.factors) a i j k).eval x y z
      ((M:ℝ) * approx L q i j k t s r) :=
  let b := min i j
  let c := max i j
  have eq : (priceA L k : ℝ) = L.mulAngle k := by
    norm_num [priceA,liftInt,Leaf.mulAngle]
  have hh := ((angle_eval h).zsmul (priceA L k*5^14)).add
    (((potential_eval h).nsmul (2^29*5^14)).add
      ((harmonic_eval h L b c).add
        (((transfers_eval h L i j).zsmul (flip q i j k*M)).add
          ((Tile.one x y z).zsmul (correction (credit L b c) (priceA L k))))))
  have he := congrArg (fun u => (side L q (angular.G L.factors) a i j k).eval x y z u)
  by
    apply Eq.mp (he _) hh
    norm_num [correction_cast,Int.cast_mul,eq,flip_cast,approx,M]
    ring

abbrev In (x : ℝ) := x ∈ Set.Icc (0.475:ℝ) 0.795

theorem unit_abs (h : In x) : |Model.unit x| ≤ 1 :=
  abs_le.mpr (by norm_num [Model.unit]; constructor <;> linarith only [h.1,h.2])

theorem angle_bound (ha : Model.Accurate) (hx : In x) (hy : In y) (hz : In z) (m : ℝ) :
    m * Model.fit x y z - |m| * (2/1000000) ≤ m * angle x y z :=
  have h := mul_le_mul_of_nonneg_left (ha x hx y hy z hz) (abs_nonneg m)
  have h₁ := (abs_le.mp ((abs_mul m _).trans_le h)).1
  by linarith only [h₁]

theorem approx_lower (ha : Model.Accurate) (hl : Model.Lower) (L : Leaf) (q : ℕ)
    (i j k : Label) (hx : In x) (hy : In y) (hz : In z) :
    (M:ℝ) * approx L q i j k x y z ≤ (N:ℝ) * L.cell q i j k x y z :=
  have e := angle_bound ha hx hy hz (L.mulAngle k)
  have h := hl x hx
  by
    norm_num [M,N,approx,Leaf.cell,Leaf.price]
    linarith only [h,e]

end T22.Moment.Cube
