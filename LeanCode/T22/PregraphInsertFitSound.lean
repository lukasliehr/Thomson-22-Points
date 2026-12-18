import T22.PregraphInsertFitCore
import T22.PregraphInsertFitCode

/-! Translate the exact identities to lower and absolute bounds
simultaneously on each of the nine intervals. -/
noncomputable section
namespace T22.Pregraph.Insert.Fit
open T22.ForceCross (R)
open T22.Pregraph.Data.Code (price)
theorem evaluate (i : Fin 9) (t : ℝ) (h : (span i).contains t)
    (hf : exactFee i = true) (hv : exactInv i = true)
    (hl : (feeRest i).ValidFee 84) (he : (invRest i).ValidInv (err i) 1485) :
    let x := coord i t
    0 ≤ rowInsert.pair ⟨key i,t⟩ - poly (lower i) x ∧
    rowInsert.pair ⟨key i,t⟩ - poly (lower i) x ≤ 84/10^12 ∧
    |poly (inv i) x - (rowInsert.inv (key i)).approx ⟨key i,t⟩| ≤ (err i:ℝ)/2^56 := by
  let x := coord i t
  let u := R.onevar 0
  have hx : |x| ≤ 1 := within i t h
  have hu : u.val x 0 0 = x := by simp [u]
  have hpt : Data.Code.coord (point i u) x 0 0 = ⟨key i,t⟩ := by
    change (⟨key i,(valR i u).val x 0 0⟩ : Side) = _
    rw [(adjusted i t).1]
  have hg : Data.Code.good (point i u) x 0 0 := by
    rw [Data.Code.good,hpt]
    exact (adjusted i t).2
  have hf' := ForcePlain.zero_sound (a:=price rowInsert (point i u) -
    ForcePlain.polyR (lower i) u - (feeRest i).code u) hf x 0 0
  rw [R.val_sub,R.val_sub,Data.Code.price_val rowInsert hg,hpt,
    ForcePlain.poly_val,hu,sub_eq_zero] at hf'
  have hv' := ForcePlain.zero_sound (a:=Pregraph.poly (rowInsert.inv (key i)).num (atR i u) -
    ForcePlain.polyR (inv i) u - (invRest i).code u) hv x 0 0
  rw [R.val_sub,R.val_sub,Pregraph.poly_val,(adjusted i t).2,
    ForcePlain.poly_val,hu,sub_eq_zero] at hv'
  have hf₀ := fee_bounds hl hx
  have hv₀ := inv_bounds he hx
  change 0 ≤ rowInsert.pair ⟨key i,t⟩ - ForcePlain.poly (lower i) x ∧
    rowInsert.pair ⟨key i,t⟩ - ForcePlain.poly (lower i) x ≤ 84/10^12 ∧
    |ForcePlain.poly (inv i) x - (rowInsert.inv (key i)).approx ⟨key i,t⟩| ≤ (err i:ℝ)/2^56
  rw [hf',abs_sub_comm,Curve.approx,hv']
  exact ⟨hf₀.1,hf₀.2,hv₀⟩

end T22.Pregraph.Insert.Fit
