import T22.LocalBoostCoordinates
import T22.LocalBoostChecks

/-! Soundness of both pair coefficients from the packed interval tests. -/
namespace T22.Boost
open scoped RealInnerProductSpace
noncomputable section
theorem inner_xyz (x y : V) :
    ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

variable {X : Config}
theorem eProd (h : Inside X) (i j : Label) : E (prod i j) ⟪X i, X j⟫ :=
  (inner_xyz (X i) (X j)).symm ▸
    ePlus (ePlus (eTimes (h.1 i 0) (h.1 j 0)) (eTimes (h.1 i 1) (h.1 j 1)))
      (eTimes (h.1 i 2) (h.1 j 2))

theorem eU (h : Inside X) (i j : Label) : E (U i j) ‖X i-X j‖ :=
  have he : 2 - 2 * ⟪X i, X j⟫ = ‖X i-X j‖ ^ 2 := by
    linarith only [norm_sub_sq_real (X i) (X j), congrArg (fun r : ℝ => r^2) (h.2 i),
      congrArg (fun r : ℝ => r^2) (h.2 j)]
  have H := eSqrt (look witU0 i j) (eMinus e2 (eTimes e2 (eProd h i j)))
  (congrArg Real.sqrt he |>.trans (Real.sqrt_sq (norm_nonneg _))) ▸ H


theorem eM (r c : Fin 66) : E (invEntry r c) (M r c) :=
  CAP.Interval.FEnc.of_enc (CAP.Interval.cst_sound 48 bias _)

theorem idx_val (i : Label) (k : Fin 3) : nidx i k = (idx i k).val :=
  show i.val*3 + k.val = k.val+3*i.val from by rw [Nat.mul_comm, Nat.add_comm]

theorem ePiece (h : Inside X) (i j x y : Label) :
    E (piece i j x y) (localPiece i j (X x) (X y)) :=
  eSum3 _ _ fun k => eSum3 _ _ fun l =>
    eTimes (h.1 x k) (eTimes (by rw [idx_val, idx_val]; exact eM _ _) (h.1 y l))

theorem eLever (h : Inside X) (i j : Label) : E (lever i j) (leverage X i j) :=
  ePlus (ePlus (ePiece h i i j j) (ePiece h i j j i))
    (ePlus (ePiece h j i i j) (ePiece h j j i i))

theorem eH (b : Bool) (h : Inside X) (i j : Label) : E (smallH b i j) (envelope b X i j) := by
  cases b
  · exact ePlus (eTimes eRad (eSqrt (look witA0 i j)
      (ePlus (eTimes e2 (eMinus e1 (eSquare (eProd h i j))))
        (eSquare (eRecip (by simpa using eK 10000))))))
      (eOver (eTimes (ePlus e1 (eMag (eProd h i j))) (eSquare eRad)) e2)
  · exact ePlus (eSqrt (look witA1 i j)
      (eTimes (eTimes eLam (eSquare eRad)) (eLever h i j)))
      (eOver (eSquare eRad) e2)

theorem eV (b : Bool) (h : Inside X) (i j : Label) :
    E (upperV b i j) (chordTop b X i j) :=
  eSqrt (look (if b then witV1 else witV0) i j)
    (ePlus (eSquare (eU h i j)) (eTimes e2 (eH b h i j)))

theorem eC (b : Bool) (h : Inside X) (i j : Label) :
    E (coeffC b i j) (c ‖X i-X j‖ (chordTop b X i j)) :=
  let u := eU h i j
  let v := eV b h i j
  eOver (eTimes e2 (ePlus (eTimes e2 u) v))
    (eTimes (eTimes (eCube u) v) (eSquare (ePlus u v)))

theorem pair_check (b : Bool) : grid (pairOk b) 22 = true := by
  cases b <;> [exact rough_check; exact fine_check]

theorem both_ok (b : Bool) (i j : Label) (ne : i ≠ j) :
    contain (coeffB b i j) (B b i j) = true ∧ contain (coeffT i j) (T i j) = true :=
  Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp (all_sound (pair_check b) i j)).resolve_left
    fun eq => ne (Fin.ext (Nat.beq_eq.mp eq)))

theorem coefficient_bounds (b : Bool) (h : Inside X) (i j : Label) (ne : i ≠ j) :
    E (B b i j) (beta b X i j) ∧ E (T i j) (half X i j) :=
  let c := eC b h i j
  let ok := both_ok b i j ne
  ⟨eContain (eOver (eTimes e180 c) (ePlus e180 c)) ok.1,
   eContain (eRecip (eTimes e2 (eCube (eU h i j)))) ok.2⟩

end
end T22.Boost
