import T22.MomentSixReal

/-! Cofactor and determinant for four unit vectors. All products are
Kronecker evaluations of degree at most four. -/
noncomputable section
namespace T22.Moment.QuadCharge
open T22.Six MvPolynomial
open scoped RealInnerProductSpace

abbrev GMat := Fin 4 → Fin 4 → Entry

def minor (g : Fin 3 → Fin 3 → Entry) : Entry :=
  let t := fun i j k => ((g 0 i).times (g 1 j)).times (g 2 k)
  (((((t 0 1 2).minus (t 0 2 1)).minus (t 1 0 2)).plus (t 1 2 0)).plus
    (t 2 0 1)).minus (t 2 1 0)

variable {x : Vector6} {g : GMat} {A : Quad}
def Represents (x : Vector6) (g : GMat) (A : Quad) :=
  ∀ i j, Value x (g i j) ⟪A i,A j⟫

theorem minor_value (hg : Represents x g A) (r s : Fin 3 → Fin 4) :
    Value x (minor (fun i j => g (r i) (s j))) ((gram4 A).submatrix r s).det := by
  have h (i j k) := ((hg (r 0) (s i)).times (hg (r 1) (s j))).times (hg (r 2) (s k))
  rw [Matrix.det_fin_three]
  exact (((((h 0 1 2).minus (h 0 2 1)).minus (h 1 0 2)).plus (h 1 2 0)).plus
    (h 2 0 1)).minus (h 2 1 0)

def side (g : GMat) : Entry :=
  (minor (fun i j => g (Fin.castSucc i) (![0,1,3] j))).neg.minus (Entry.rat 47 1000)

theorem side_value (hg : Represents x g A) :
    Value x (side g) (Minor.cof (A 0) (A 1) (A 2) (A 3) - 0.047) := by
  have h := (minor_value hg Fin.castSucc ![0,1,3]).neg.minus
    (Value.rat 47 1000 (by decide))
  rw [Matrix.det_fin_three,show ((47:ℤ):ℝ)/(↑(1000:ℕ)) = 0.047 by norm_num] at h
  exact h

def det (g : GMat) : Entry :=
  Entry.sumF (fun j : Fin 4 =>
    (((Entry.integer 1).neg.power j.val).times (g 0 j)).times
      (minor (fun u v => g u.succ (j.succAbove v))))

theorem det_zero (hg : Represents x g A) : Value x (det g) 0 := by
  rw [←rank_identity A,Matrix.det_succ_row_zero]
  exact Value.sumF fun j =>
    (((Value.one.neg.power j.val).times (hg 0 j)).times (minor_value hg Fin.succ j.succAbove))

end T22.Moment.QuadCharge
