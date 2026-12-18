import T22.LocalRimLocal

/-! A face is charged to its three sorted edges. The opposite vertex
receives one angular term and each inserted edge contributes one of
the two sides of a hinge. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open Moment Moment.Marked Rank.Labels
open scoped RealInnerProductSpace

def hit (x y : ℝ) := decide (x < 0.475 ∨ y < 0.475)

namespace Extra

variable (E : Extra)

def starTerm (q : ℕ) (Y : Config) (i j k : Label) :=
  (wt (E.star k true) - wt (E.star k false)) *
    (Strong.corner Y i j k - 2*Real.pi/Rank.degree q k)

def rimCharge (B : Border) (Y : Config) (i j k : Label) :=
  let x := ⟪Y i,Y j⟫
  let y := ⟪Y i,Y k⟫
  let z := ⟪Y j,Y k⟫
  wt B.delaunay * Price.Chart.excess (Y i) (Y j) (Y k) +
    B.coeff x * Rim.P x y z + wt B.quartic * Rim.R x y z

def edgeTerm (q w : ℕ) (Y : Config) (i j k : Label) :=
  let x := ⟪Y i,Y j⟫
  let v := (segment w i j).coord x
  let l := hit ⟪Y i,Y k⟫ ⟪Y j,Y k⟫
  if x < 0.475 then
    Transfer.value (E.transfer.inserted i j) v -
      Strong.sign q i j k * Transfer.value (E.offset i j) v -
      rimCharge (E.rim i j) Y i j k
  else (if l then Transfer.value (E.transfer.lost i j) v else 0) -
    contactFee (E.rim i j) l x

def item (q w : ℕ) (Y : Config) (i j k : Label) :=
  if Strong.face q i j k then E.starTerm q Y i j k + E.edgeTerm q w Y i j k else 0

variable {Y : Config} {q w : ℕ} {i j k : Label}
theorem order_val (u : Vector3) (q : ℕ) (i j k : Label) :
    (order q i j k).atV u = Strong.sign q i j k := by
  simp only [order,Code.v_sum,Strong.sign]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : Fin.ofNat 22 l.val = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
  rw [e,Strong.orient]
  split_ifs <;> simp

theorem onWeak_le (s : Setup Y q w) (hf : Strong.face q i j k = true)
    (hw : ⟪Y i,Y j⟫ < 0.475) (B : Border) (m : ℕ) (u : Vector3) (x y z : Code)
    (hx : x.atV u = ⟪Y i,Y j⟫) (hy : y.atV u = ⟪Y i,Y k⟫) (hz : z.atV u = ⟪Y j,Y k⟫) :
    (Code.onWeak B m x y z).atV u ≤ -rimCharge B Y i j k := by
  have ee : Spot.weak = place (x.atV u) (y.atV u) (z.atV u) := by simp [place,hx,hw]
  have ha := Code.v_angle u true m x y z
  rw [←ee] at ha
  simp only [Code.onWeak,Code.v_add,Code.v_mul,Code.v_sub,Code.v_pow,Code.v_one,
    Code.v_weight,Code.v_posForm,Code.v_inserted,Code.v_P,Code.v_R,ha,
    Code.v_incident,hx,hy,hz,rimCharge,Border.coeff]
  linarith only [mul_le_mul_of_nonneg_left (weak_price s m hf hw) (wt_nn B.delaunay)]

theorem edge_le (s : Setup Y q w) (hf : Strong.face q i j k = true)
    (u : Vector3) (x y z v : Code) (p : Spot)
    (hx : x.atV u = ⟪Y i,Y j⟫) (hy : y.atV u = ⟪Y i,Y k⟫)
    (hz : z.atV u = ⟪Y j,Y k⟫) (hv : v.atV u = (segment w i j).coord ⟪Y i,Y j⟫)
    (hp : p = place ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫) :
    (Code.faceSide (E.rim i j) (E.rev i j k) (E.transfer.lost i j)
       (E.transfer.inserted i j) p x y z v -
       (if p = .weak then order q i j k * Code.credit (E.offset i j) v else 0)).atV u
      ≤ E.edgeTerm q w Y i j k := by
  by_cases h : ⟪Y i,Y j⟫ < 0.475
  · have ep : p = .weak := by simp [hp,place,h]
    simp only [ep,Code.faceSide,if_true,Code.v_add,Code.v_sub,Code.v_mul,
      Code.credit_val,order_val,hv,edgeTerm,h]
    linarith only [onWeak_le s hf h (E.rim i j) (E.rev i j k) u x y z hx hy hz]
  · simp only [place,h,if_false] at hp
    by_cases a : ⟪Y i,Y k⟫ < 0.475
    · simp [hp,a,Code.faceSide,Code.credit_val,hv,Code.v_onContact,hx,edgeTerm,hit,h]
    by_cases b : ⟪Y j,Y k⟫ < 0.475
    · simp [hp,a,b,Code.faceSide,Code.credit_val,hv,Code.v_onContact,hx,edgeTerm,hit,h]
    simp [hp,a,b,Code.faceSide,Code.v_onContact,hx,edgeTerm,hit,h]

theorem side_le (s : Setup Y q w) (hf : Strong.face q i j k = true)
    (u : Vector3) (x y z v : Code) (p : Spot)
    (hx : x.atV u = ⟪Y i,Y j⟫) (hy : y.atV u = ⟪Y i,Y k⟫)
    (hz : z.atV u = ⟪Y j,Y k⟫) (hv : v.atV u = (segment w i j).coord ⟪Y i,Y j⟫)
    (hp : p = place ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫) :
    (E.side q i j k p x y z v).atV u ≤ E.item q w Y i j k := by
  have hd : 0 < Rank.degree q k := Nat.zero_lt_of_lt (s.s.deg k).1
  have hc (b : Bool) : (Code.angle b (E.rev i j k) p x y z).atV u =
      estimate b (E.rev i j k) ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ := by
    simpa only [hx,hy,hz,← hp] using Code.v_angle u b (E.rev i j k) x y z
  have ha := E.edge_le s hf u x y z v p hx hy hz hv hp
  simp only [Code.v_sub] at ha
  have h (b : Bool) := mul_le_mul_of_nonneg_left
    (cap_le s b (E.rev i j k) hf) (wt_nn (E.star k b))
  have h₁ := h false
  have h₂ := h true
  simp only [Theta.sign,Bool.false_eq_true,if_true,if_false] at h₁ h₂
  simp only [side,Code.v_sub,Code.v_add,Code.v_mul,Code.v_weight,hc,Code.v_cap u _ hd,
    item,hf,if_true,starTerm]
  linarith only [ha,h₁,h₂]

end Extra
end T22.Labelled.Seal.Marked
