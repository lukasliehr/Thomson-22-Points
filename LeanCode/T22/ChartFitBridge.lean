import T22.ChartFitTail

/-! The error is the sum of the analytic error, the tail mass, and
the checked difference between the two polynomials on the cell. -/
noncomputable section
namespace T22.Price.Chart.Fit.Lift
open CAP CAP.Bernstein
open Rank.Symbolic.Poly (check check_sound)

def units (w : Bool) (x y z : ℝ) : Fin 3 → ℝ :=
  ![Height.unit w false x, Height.unit false w y, Height.unit false w z]

def AccurateAt (w : Bool) (a : Fin 12) : Prop :=
  ∀ (i j k : ℕ), i < count w false → j < count false w → k < count false w →
  ∀ (u v t : ℝ), u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    |2^26*value (coord w false i u) (coord false w j v) (coord false w k t) a -
        eval u v t (fun l m n => (tensor w i j k l m n a:ℝ))| ≤
      if a.val < 3 then (1100:ℝ) else 810

def Near (w : Bool) (a : Fin 12) (S : Source) (p q r : Fin 3) (e : ℝ) : Prop :=
  ∀ x y z : ℝ, x ∈ box w false → y ∈ box false w → z ∈ box false w →
    let c := units w x y z
    |value x y z a - S.model (c p) (c q) (c r)| ≤ e

theorem unit_le (w r : Bool) (x : ℝ) (hx : x ∈ box w r) : |Height.unit w r x| ≤ 1 := by
  cases w <;> cases r <;> norm_num [Height.unit,lo,hi,width,box] at hx ⊢ <;>
    apply abs_le.mpr <;> constructor <;> linarith only [hx.1,hx.2]

theorem budget {x m a b d t e E : ℝ} (h1 : |x - m / 2^52| ≤ e)
    (h2 : |m-a| ≤ t) (h3 : |a/2^26-b| ≤ d)
    (h : 2^26*e + t/2^26 + d ≤ E) :
    |2^26*x-b| ≤ E := by
  rw [abs_le] at *
  constructor <;> linarith

theorem certify (m : Job) (S : Source) (p q r : Fin 3) (e : ℝ) (cost : ℕ)
    (hw : 1 ≤ m.W) (hn : 5 ≤ m.n) (hs : m.n+1 ≤ S.m)
    (htail : S.tail (m.n+1) = cost)
    (ha : 2^26 * e + (cost:ℝ)/2^26 + (m.err:ℝ) ≤
        if m.r.val < 3 then (1100:ℝ) else 810)
    (hc : Near m.weak m.r S p q r e)
    (hd : dataOk m.origin m.data = true)
    (he : check m.origin m.data 1 (series S (m.n+1) p q r) = true)
    (hb : m.sectionOK 0 m.size) :
    AccurateAt m.weak m.r := by
  intro i j k hi hj hk u v t hu hv ht
  let x := coord m.weak false i u
  let y := coord false m.weak j v
  let z := coord false m.weak k t
  let c := units m.weak x y z
  have hx := coord_box hi hu
  have hy := coord_box hj hv
  have hz := coord_box hk ht
  have hn' (a : Fin 3) : |c a| ≤ 1 := by
    fin_cases a
    · exact unit_le _ _ _ hx
    · exact unit_le _ _ _ hy
    · exact unit_le _ _ _ hz
  have h₁ := hc x y z hx hy hz
  have h₂ := discarded S hs (hn' p) (hn' q) (hn' r)
  rw [htail] at h₂
  have h₃ := Job.bound hw hn hd hb hi hj hk hu hv ht
  have h₄ := check_sound he (Height.unit m.weak false x) (Height.unit false m.weak y)
    (Height.unit false m.weak z)
  rw [series_val,Nat.cast_one,one_mul] at h₄
  change S.val (m.n+1) (c p) (c q) (c r) = _ at h₄
  refine budget h₁ h₂ ?_ ha
  unfold Job.reference at h₃
  rw [h₄,show ∀ a : ℝ, a / 2^26 = 2^26 * (a/2^52) by intro a; ring]
  exact h₃

end T22.Price.Chart.Fit.Lift
