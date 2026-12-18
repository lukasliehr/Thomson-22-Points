import T22.ParamChordTest

/-! On each subinterval the two square-root tangents share the chord
and chord-cubed degree-19 columns. Their centers are constant over the
twenty Bernstein coefficients of that subinterval. -/
noncomputable section
namespace T22.Price.Chart.Nonedge
open CAP Finset
open Cal (Segment J Row row basis)
open Cal.Core (grid wt common mon3 mon3_eval den ev combine)
open Lanes (Box left right)
set_option maxHeartbeats 1500000

theorem line_bound {c y d u : ℤ} (h : line c y d u = true) :
    (2:ℝ)^26*(c*c*(d:ℝ) + (precision:ℝ)*precision*y) ≤ (u:ℝ)*(2*c*precision*d) := by
  have e := (Int.cast_le (R := ℝ)).mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)
  simpa only [Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat] using e

theorem weighted_line {r t : ℝ} {w : J → ℝ} {c : ℤ} {y d u : J → ℤ}
    (hw : ∀ j, 0 ≤ w j) (hd : ∑ j, w j*(d j:ℝ) = r)
    (hy : ∑ j, w j*(y j:ℝ) = r*t^2) (hr : 0 < r)
    (h : ∀ j, line c (y j) (d j) (u j) = true) :
    2^26*(r*t) ≤ ∑ j, w j*((u j:ℝ)*d j) := by
  have hc : (0:ℝ) < c := Int.cast_pos.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp (h 0)).1)
  have hp : (0:ℝ) < precision := by norm_num [precision]
  have he : (2:ℝ)^26*(c*c*r + (precision:ℝ)*precision*(r*t^2)) ≤
      (2*c*precision) * ∑ j, w j * ((u j:ℝ)*d j) := by
    rw [← hy, ← hd]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by
      have hh := mul_le_mul_of_nonneg_left (line_bound (h j)) (hw j)
      linarith only [hh]
  refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 2*c*precision by positivity)
  have sq := mul_nonneg hr.le (sq_nonneg ((c:ℝ)-precision*t))
  linarith only [sq,he]

theorem cube_total {a b : ℤ} {x y r : ℝ} (hs : x+y = 1)
    (hr : a*x+b*y = grid*r) :
    (∑ j : J, (wt x y j / common) * (cubeR a b j : ℝ)) = r^3 := by
  apply combine (x := x) (y := y) (cubeR a b)
  change ev x y (Cal.Core.mix (1024*grid^16) (mon3 a b)) = _
  rw [Cal.Core.ev_mix,mon3_eval,hs,hr]
  simp only [common,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  ring

def base (b : Box) (h : Cal.Core.Good b) (s : Segment) {x y r : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = 1)
    (hr : left b s*x+right b s*y = grid*r) :
    Price.Table (fun k : Fin 7 => k.val+1) r (Cal.Core.p' b s) (Cal.Core.q' b s) where
  w j := wt x y j / common
  d j := den (left b s) (right b s) j
  b j := Cal.Core.num (left b s) (right b s) 0 j
  c j i := Cal.Core.num (left b s) (right b s) (i.val+1) j
  w_nonneg j := div_nonneg (mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)) Cal.Core.common_pos.le
  d_pos j := by exact_mod_cast Cal.Core.den_pos h s j
  den := combine _ (Cal.Core.ev_den hs hr)
  base := combine _ ((Cal.Core.ev_base hs (left b s) (right b s)).trans (mul_one _).symm)
  num i := combine _ (Cal.Core.ev_num hs hr i)
  base_lo j := by exact_mod_cast Cal.Core.base_low h s j
  lo j i := by exact_mod_cast (Cal.Core.bounds h s j i).1
  hi j i := by exact_mod_cast (Cal.Core.bounds h s j i).2

theorem lengths {d : ℕ} (hc : Certified d) (h : Cal.Core.Good (basis d))
    (s : Segment) {x y r p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = 1)
    (he : left (basis d) s*x + right (basis d) s*y = grid*r) (hr : 0 < r)
    (hp : p^2 = 4-r^2) :
    let T := base (basis d) h s hx hy hs he
    (2:ℝ)^26*(r*p) ≤ ∑ j, T.w j*((length (info d).upper (row s j):ℝ)*T.d j) ∧
    (2:ℝ)^26*(r*r) ≤ ∑ j, T.w j*((length (info d).lower (row s j):ℝ)*T.d j) := by
  let T := base (basis d) h s hx hy hs he
  let D := fun j : J => den (left (basis d) s) (right (basis d) s) j
  let F := fun j : J => cubeR (left (basis d) s) (right (basis d) s) j
  have hd : (∑ j, T.w j * (D j:ℝ)) = r := T.den
  have hm : (∑ j, T.w j * (F j:ℝ)) = r^3 := cube_total hs he
  have hplus : (∑ j, T.w j * ((4*D j - F j:ℤ):ℝ)) = r*p^2 := by
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,mul_sub,sum_sub_distrib,
      show ∀ a b : ℝ, a*(4*b)=4*(a*b) by intros; ring, ← mul_sum,hd,hm,hp]
    ring
  have hline (j : J) := Bool.and_eq_true_iff.mp
    (Lanes.every_spec (Lanes.every_spec (Bool.and_eq_true_iff.mp hc).2 s) j)
  exact ⟨weighted_line (c := center (info d).centerP s)
      (u := fun j => length (info d).upper (row s j)) T.w_nonneg hd hplus hr
      (fun j => (hline j).1),
    weighted_line (c := center (info d).centerM s)
      (u := fun j => length (info d).lower (row s j)) T.w_nonneg hd
      (hm.trans (by ring : r^3 = r*r^2)) hr (fun j => (hline j).2)⟩

end T22.Price.Chart.Nonedge
