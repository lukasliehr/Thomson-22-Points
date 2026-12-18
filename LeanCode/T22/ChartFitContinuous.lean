import T22.ChartFitEval

/-! The relation with the multivariate polynomial extends to the edges
and corners of the cube. No division by a zero coordinate is needed. -/
noncomputable section
namespace T22.Price.Chart.Fit.Lift
open Finset CAP CAP.Bernstein

theorem remove_exception (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g)
    (h : ∀ x, 1-x ≠ 0 → f x = g x) (x : ℝ) : f x = g x :=
  have hc : ({1}ᶜ : Set ℝ) ⊆ {y | f y = g y} :=
    fun y hy => h y (sub_ne_zero.mpr (Ne.symm (show y ≠ 1 from hy)))
  closure_minimal hc (isClosed_eq cf cg) ((dense_compl_singleton (1:ℝ)) x)

theorem both_cont {F G H : ℝ → ℝ} (n d : ℕ) (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous H) :
    Continuous (fun x => Phi (n+1) (weights n (F x) (G x) (H x)) (digits n d)) ∧
    Continuous (fun x => raw d (F x) (G x) (H x)) := by
  simp only [Phi_cube,weights,hwω,hw,point,if_true,show ¬(1:ℕ)=0 by decide,show ¬(2:ℕ)=0 by decide,
    show ¬(2:ℕ)=1 by decide,if_false,raw,Fit.eval,eval₁,basis]
  constructor <;> fun_prop

theorem exact_value {n : ℕ} (hn : 5 ≤ n) (d : ℕ) (x y z : ℝ) :
    Phi (n+1) (weights n x y z) (digits n d) = raw d x y z :=
  let ⟨ax,bx⟩ := both_cont n d continuous_id (continuous_const (y := y)) (continuous_const (y := z))
  remove_exception _ _ ax bx (fun a ha =>
    let ⟨ay,by'⟩ := both_cont n d (continuous_const (y := a)) continuous_id (continuous_const (y := z))
    remove_exception _ _ ay by' (fun b hb =>
      let ⟨az,bz⟩ := both_cont n d (continuous_const (y := a)) (continuous_const (y := b)) continuous_id
      remove_exception _ _ az bz (fun _ hc => real_form hn d ha hb hc) z) y) x

theorem offset (w : Bool) (i j k : ℕ) (r : Fin 12) (x y z : ℝ) :
    Fit.eval x y z (fun a b c => (tensor w i j k a b c r : ℝ)) =
    raw (column w i j k r) x y z - 2^28 := by
  simp only [raw,data,tensor,Fit.eval,eval₁,Int.cast_sub,Int.cast_natCast,Int.cast_pow,
    Int.cast_ofNat,mul_sub,sum_sub_distrib,← sum_mul, sum_one, one_mul]

end T22.Price.Chart.Fit.Lift
