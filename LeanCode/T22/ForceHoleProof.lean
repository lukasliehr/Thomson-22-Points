import T22.ForceHoleSignXXY
import T22.ForceHoleSignYYY
import T22.ForceHoleIdentityXXY
import T22.ForceHoleIdentityYYY

/-! The two full triple comparisons, including all permutations. -/
namespace T22.ForceHole
open ForceBern
open ForceCross (R det_swap det_rotate)

theorem orderedTwo {x y z : ℝ} (a : pp.contains x) (b : pp.contains y)
    (c : rr.contains z) (d : 0 ≤ det x y z) (e : pp.coord x ≤ pp.coord y) :
    0 ≤ two x y z :=
  have h := HoleXXY.ordered.on_box HoleXXY.cone_ok a b c e (by simp) d
  have h₀ := (div_nonneg h (Nat.cast_nonneg HoleXXY.scale)).trans_eq
    (R.agreesR_sound (by decide : 0 < HoleXXY.scale) identityXXY _ _ _).symm
  by
    change 0 ≤ Code.twoExpr.val (pp.coord x) (pp.coord y) (rr.coord z) at h₀
    simpa only [Code.two_val,(Span.param (by decide : 0 < width pp) a).2,
    (Span.param (by decide : 0 < width pp) b).2,(Span.param (by decide : 0 < width rr) c).2] using h₀

theorem boundTwo : twoBound :=
  fun x y _ a b c d => (le_total (pp.coord x) (pp.coord y)).elim (orderedTwo a b c d) fun h =>
    (orderedTwo b a c (d.trans_eq (det_swap _ _ _)) h).trans_eq (two_swap _ _ _)

theorem orderedThree {x y z : ℝ} (a : rr.contains x) (b : rr.contains y)
    (c : rr.contains z) (d : 0 ≤ det x y z) (e : rr.coord x ≤ rr.coord y)
    (f : rr.coord y ≤ rr.coord z) : 0 ≤ three x y z :=
  have h := HoleYYY.ordered.on_box HoleYYY.cone_ok a b c e (fun _ => f) d
  have h₀ := (div_nonneg h (Nat.cast_nonneg HoleYYY.scale)).trans_eq
    (R.agreesR_sound (by decide : 0 < HoleYYY.scale) identityYYY _ _ _).symm
  have hw : 0 < width rr := by decide
  by
    change 0 ≤ Code.threeExpr.val (rr.coord x) (rr.coord y) (rr.coord z) at h₀
    simpa only [Code.three_val,(Span.param hw a).2,(Span.param hw b).2,(Span.param hw c).2] using h₀

theorem sortedThree {x y z : ℝ} (a : rr.contains x) (b : rr.contains y)
    (c : rr.contains z) (d : 0 ≤ det x y z) (e : rr.coord x ≤ rr.coord y) : 0 ≤ three x y z :=
  (le_total (rr.coord y) (rr.coord z)).elim
    (orderedThree a b c d e)
    (fun zy => (le_total (rr.coord x) (rr.coord z)).elim
      (fun xz =>
        (orderedThree a c b
          (d.trans_eq ((det_rotate _ _ _).trans
            ((det_swap _ _ _).trans (det_rotate _ _ _).symm))) xz zy).trans_eq
          ((three_rotate x z y).trans ((three_swap z y x).trans (three_rotate x y z).symm)))
      (fun zx =>
        (orderedThree c a b (d.trans_eq (det_rotate _ _ _).symm) zx e).trans_eq
          (three_rotate _ _ _)))

theorem boundThree : threeBound :=
  fun x y _ a b c d => (le_total (rr.coord x) (rr.coord y)).elim (sortedThree a b c d) fun h =>
    (sortedThree b a c (d.trans_eq (det_swap _ _ _)) h).trans_eq (three_swap _ _ _)

end T22.ForceHole
#print axioms T22.ForceHole.boundTwo
#print axioms T22.ForceHole.boundThree
