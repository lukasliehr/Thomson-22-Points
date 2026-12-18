import T22.RefStrongRoutes

noncomputable section
namespace T22.Labelled.Seal.Case
open T22.Labelled.Kronecker Entry MvPolynomial Finset
open CAP.Wsos (Params)
open scoped RealInnerProductSpace

variable (g : Case)

def expense (a : Entry) (b : ℕ) : Bool :=
  Digits.check pairLayout 1 a.neg &&
    decide (-(Digits.score pairLayout.W 1 a.neg.num)*10^30 ≤ (b : ℤ)*a.den)

theorem expense_bound {a : Entry} {p : Poly} {b : ℕ} (h : Models pairLayout a p)
    (ok : expense a b = true) :
    10^30 * eval (0 : Vector3) p ≤ (b : ℝ) :=
  let ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp ok
  have hx : Cube 0 := fun _ => by simp
  have hb := Digits.bound h.neg pairSound hc hx
  have he : -(Digits.score pairLayout.W 1 a.neg.num : ℝ)*10^30 ≤ (b:ℝ)*a.den :=
    by exact_mod_cast of_decide_eq_true ht
  (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr h.1 : (0:ℝ)<a.den)).mp
    (by rw [map_neg] at hb
        change _ ≤ (a.den : ℝ) * -(eval (0 : Vector3)) p at hb
        linarith only [hb,he])

def costs (i : Label) : Bool :=
  expense (g.rooted i i i (integer 1) (integer 1) (integer 1) (integer 0) (integer 0))
    (slot g.led.roots i.val) &&
  expense (g.zonal i i (integer 1)) (slot g.led.traces i.val)

theorem cost_bounds (ok : validStore g.rows = true) {Y : Config} (ha : admissible Y)
    (i : Label) (h : g.costs i = true) :
    10^30 * g.forms.roots Y i i i ≤ g.led.rawRoot i ∧
    10^30 * g.forms.zonal Y i i ≤ g.led.rawZ i :=
  let ⟨hr,hz⟩ := Bool.and_eq_true_iff.mp h
  have er := expense_bound (g.rooted_eq ok Models.one Models.one Models.one
    (g.at_root i) (g.at_root i)) hr
  have ez := expense_bound (g.zonal_eq ok i i Models.one) hz
  ⟨by simpa only [← g.forms.eval_rootCost ha,Data.rootCost,Ledger.rawRoot] using er,
   by simpa only [g.forms.eval_zonalPoly Y 0 i i (Data.eval_one ha 0 i),Ledger.rawZ] using ez⟩

def credit (i j k : Label) := g.led.rawTriple i j k / 10^30

def Total : Prop := g.led.totalCheck 185287536150000000001 = true

theorem total_bound (ok : validStore g.rows = true) (hc : ∀ i, g.costs i = true)
    (h : g.Total) {Y : Config} (ha : admissible Y) :
    185.28753615 < lower (g.forms.roots Y) g.credit (g.forms.zonal Y) g.billed :=
  have e := Ledger.total_raw (t := g.led) (b := 185287536150000000001) h
  have r : 10^30 * (∑ i, g.forms.roots Y i i i) ≤ ∑ i, g.led.rawRoot i :=
    (mul_sum _ _ _).trans_le (sum_le_sum fun i _ => (g.cost_bounds ok ha i (hc i)).1)
  have z : 10^30 * trace (g.forms.zonal Y) ≤ ∑ i, g.led.rawZ i :=
    (mul_sum _ _ _).trans_le (sum_le_sum fun i _ => (g.cost_bounds ok ha i (hc i)).2)
  have tr : CAP.Wsos.dsum3 g.credit = CAP.Wsos.dsum3 g.led.rawTriple / 10^30 :=
    by simp only [CAP.Wsos.dsum3,CAP.ThreePoint.sum3,credit,sum_div,ite_div,zero_div]
  have ps : off g.billed = off g.led.rawLoss / 10^30 :=
    by simp only [off,billed,sum_div,ite_div,zero_div]
  by rw [lower,tr,ps]
     norm_num at e
     linarith only [e,r,z]

end T22.Labelled.Seal.Case
