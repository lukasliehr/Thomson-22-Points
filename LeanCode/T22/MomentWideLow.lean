import T22.MomentMarkLow

/-! Variable-rank position, second-compound and traceless forms for
the ordinary weak graphs. The position form can be unweighted or
localised with any subset of the twelve affine endpoint weights. -/
noncomputable section
namespace T22.Moment.MarkCharge
open T22.Six QuadCharge MvPolynomial
open scoped RealInnerProductSpace

structure WideRank where
  direct : Bool
  t : ℕ
  tensor : List ℕ
  fit : LowRank

def widePositions (a : ℕ) (p : WideRank) : Entry :=
  let d := p.fit
  let v := d.payload.positions
  if p.direct then
    positionLow (gram a) 64 58 d.v (fun j => thin (v.getD j.val 0))
  else Entry.sumF (fun i : Fin 12 =>
    if v.getD (4*i.val) 0 = 0 then Entry.integer 0 else (tip a .full i).times
    (positionLow (gram a) 64 58 d.v (fun j => thin (v.getD (4*i.val+j.val) 0))))

def wideTensor (a : ℕ) (p : WideRank) : Entry :=
  if p.t = 0 then Entry.integer 0 else
    Six.Low.matrix (Six.traceless (gram a)) 64 58 p.t (fun j => thin (p.tensor.getD j.val 0))

def wideForm (a : ℕ) (p : WideRank) : Entry :=
  let d := p.fit
  let f := square 2 64 58 d.f (broad d.payload.free)
  let e := Entry.sumF (fun j : Fin 6 => (near a .full j).times
    (square 1 64 58 d.e (thin (d.payload.ends.getD j.val 0))))
  let c := cmpdLow (gram a) 64 58 d.c (fun j => thin (d.payload.compound.getD j.val 0))
  ((f.plus e).plus c).plus ((widePositions a p).plus (wideTensor a p))

def wideCharge (a : ℕ) (p : WideRank) :=
  let d := p.fit.payload
  (Entry.rat 2 (d.count+1)).times
    ((wideForm a p).plus ((Entry.rat (d.sideMass:ℤ) (4^d.bits)).times (side (gram a))))

def wideLoss (f : Part4) (p : WideRank) :=
  (((Entry.rat p.fit.payload.rank (2^52)).times (det (gram f.tags))).minus
    (wideCharge f.tags p)).minus (termsAt f .full)

variable {x : Vector6} {A : Quad} {a : ℕ}

theorem positions_nn (h : Edges x A a .full) (p : WideRank) : NN x (widePositions a p) := by
  unfold widePositions
  dsimp only
  split
  · exact positionLow_correct (X:=A) h.rep 64 58 _ (by decide) (by decide) _
  · apply NN.sumF
    intro i
    split
    · exact natural 0
    · exact (tip_nn h i).times (positionLow_correct (X:=A) h.rep 64 58 _
        (by decide) (by decide) _)

theorem tensor_nn (h : Edges x A a .full) (p : WideRank) : NN x (wideTensor a p) := by
  unfold wideTensor
  split
  · exact natural 0
  have hh : Models params (Entry.rat 1 2) (C (1/2 : ℝ)) :=
    (Models.rat _ _ (by decide : 0 < (2:ℕ))).congr (by norm_num)
  have ht : Models params (Entry.rat 1 3) (C (1/3 : ℝ)) :=
    (Models.rat _ _ (by decide : 0 < (3:ℕ))).congr (by norm_num)
  exact Six.Low.matrix_correct (g:=Six.traceless (gram a))
    (fun i j =>
      let u := edgeDiag i
      let v := edgeDiag j
      let ⟨_,h₁,e₁⟩ := h.rep u.1 v.1
      let ⟨_,h₂,e₂⟩ := h.rep u.2 v.2
      let ⟨_,h₃,e₃⟩ := h.rep u.1 v.2
      let ⟨_,h₄,e₄⟩ := h.rep u.2 v.1
      let ⟨_,h₅,e₅⟩ := h.rep u.1 u.2
      let ⟨_,h₆,e₆⟩ := h.rep v.1 v.2
      ⟨_,(((h₁.times h₂).plus (h₃.times h₄)).times hh).minus ((h₅.times h₆).times ht),
        by simp only [map_sub,map_mul,map_add,eval_C,e₁,e₂,e₃,e₄,e₅,e₆,mul_one_div]; rfl⟩)
    (positive_traceless (fun i => A (edgeDiag i).1) (fun i => A (edgeDiag i).2))
    (fun i j => by simp only [real_inner_comm,mul_comm])
    64 58 p.t (by decide) (by decide) _

theorem wide_nn (h : Edges x A a .full) (p : WideRank) : NN x (wideCharge a p) := by
  apply NN.times
  · exact (Value.rat _ _ (by positivity)).nn (by positivity)
  apply NN.plus
  · apply NN.plus
    · apply NN.plus
      · exact (low_square 2 _ (by decide) _).plus
          (NN.sumF fun j => (near_nn h j).times (low_square 1 _ (by decide) _))
      · exact cmpdLow_correct (X:=A) h.rep 64 58 _ (by decide) (by decide) _
    · exact (positions_nn h p).plus (tensor_nn h p)
  · exact ((Value.rat _ _ (by positivity)).nn (by positivity)).times h.minor

theorem wide_solved {f : Part4} (p : WideRank)
    (ok : quick f.units (wideLoss f p) = true) : Charged f .full := by
  intro x A h
  obtain ⟨g,hg,he⟩ := wide_nn h p
  have hv : Value x (wideCharge f.tags p) (MvPolynomial.eval x g) := ⟨g,hg,rfl⟩
  have v := ((Value.rat p.fit.payload.rank (2^52) (by decide)).times (det_zero h.rep)).minus hv
  have hh := quick_bound (v.minus (terms_eq f)) ok h.cube
  rw [mul_zero,zero_sub] at hh
  linarith only [he,hh]

end T22.Moment.MarkCharge
