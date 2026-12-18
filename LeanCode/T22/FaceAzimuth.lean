import T22.FaceAngles
import T22.FaceBase
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-! Count triangular sectors at a degree-six pole. We order actual
azimuths independently of the auxiliary perturbation used for the map. -/
noncomputable section
open Real Finset Submodule T22.DrawingCounts
open scoped RealInnerProductSpace Classical
namespace T22.Drawing.Angle

def xy (x : V) : ℂ := ⟨x 0,x 1⟩
def pole : V := !₂[0,0,1]
def prodAt (p q θ : ℝ) : ℝ := p*q + rad p * rad q * cos θ

theorem pole_unit : ‖pole‖ = 1 := by
  simp [pole, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem z_coord (x : V) : ⟪pole,x⟫ = x 2 := by
  simp [pole, Face.inner_xyz]

theorem radial {x : V} (hx : ‖x‖ = 1) : Complex.normSq (xy x) = 1-(x 2)^2 := by
  rw [Complex.normSq_apply, xy]
  exact show x 0*x 0 + x 1*x 1 = 1-(x 2)^2 by
    linarith only [Face.inner_xyz x x, real_inner_self_eq_norm_sq x, congrArg (·^2) hx]

theorem polar_product {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x,y⟫ = prodAt (x 2) (y 2) ((xy x).arg - (xy y).arg) := by
  rw [Face.inner_xyz, prodAt, rad,rad, ← radial hx, ← radial hy,
    ← Complex.norm_def, ← Complex.norm_def, Real.cos_sub]
  rw [mul_add, mul_mul_mul_comm ‖xy x‖ ‖xy y‖, mul_mul_mul_comm ‖xy x‖ ‖xy y‖,
    Complex.norm_mul_cos_arg, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
    Complex.norm_mul_sin_arg]
  exact add_comm _ _

theorem coordinates {z : V} (hz : ‖z‖ = 1) :
    ∃ φ : V → ℝ, (∀ x y, φ x < φ y + 2*π) ∧ ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 →
      ⟪x,y⟫ = prodAt ⟪z,x⟫ ⟪z,y⟫ (φ x - φ y) := by
  let g := reflection (ℝ ∙ (z-pole))ᗮ
  exact
    have hg : g z = pole := reflection_sub (hz.trans pole_unit.symm)
    have h (x : V) : g x 2 = ⟪z,x⟫ :=
      (z_coord (g x)).symm.trans ((congrArg (fun y => ⟪y,g x⟫) hg.symm).trans
        (g.inner_map_map _ _))
    ⟨fun x => (xy (g x)).arg,fun _ _ => Complex.arg_lt_arg_add_two_pi _ _,fun x y hx hy => by
      simpa only [h, g.inner_map_map] using
        polar_product ((g.norm_map x).trans hx) ((g.norm_map y).trans hy)⟩

def step (i : Fin 6) : Fin 6 := i+1

theorem step_ne : ∀ i : Fin 6, step i ≠ i := by decide
theorem no_pair : ∀ i j : Fin 6, i = step j → step i = j → False := by decide

def nextDist (φ : Fin 6 → ℝ) (k : Fin 6) :=
  φ (step k) - φ k + if k = 5 then 2*π else 0

theorem next_cos (φ : Fin 6 → ℝ) (k : Fin 6) :
    cos (nextDist φ k) = cos (φ (step k) - φ k) :=
  if e : k = 5 then by rw [nextDist,if_pos e,Real.cos_add_two_pi] else by rw [nextDist,if_neg e,add_zero]

theorem total (φ : Fin 6 → ℝ) : ∑ i, nextDist φ i = 2*π := by
  simp [nextDist,step,sum_add_distrib,sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1:Fin 6)) φ)

theorem next_pos (φ : Fin 6 → ℝ) (h : Monotone φ) (w : ∀ i j, φ i < φ j + 2*π)
    (k : Fin 6) : 0 ≤ nextDist φ k :=
  if e : k = 5 then
    by rw [nextDist,if_pos e]; linarith only [w k (step k)]
  else
    have he : k ≤ step k := (by decide : ∀ j : Fin 6, j ≠ 5 → j ≤ step j) k e
    by rw [nextDist,if_neg e,add_zero]; exact sub_nonneg.mpr (h he)

variable {Y : Config} {c : Label}

def linked (Y : Config) (f : Fin 6 → Label) :=
  univ.filter fun i => Adj Y (f (step i)) (f i)

theorem three_links (hy : admissible Y) (g : Gaps Y) (hd : degree Y c = 6) :
    ∃ f : Fin 6 → Label, Function.Injective f ∧ (∀ i, Adj Y c (f i)) ∧ 3 ≤ (linked Y f).card :=
  have ⟨ψ,w,hp⟩ := coordinates (hy.2 c)
  let p := (neighbors Y c).orderEmbOfFin hd
  let e := Tuple.sort (fun i => ψ (Y (p i)))
  let f := fun i => p (e i)
  let φ := fun i => ψ (Y (f i))
  have inj : Function.Injective f := p.injective.comp e.injective
  have H (i) : Adj Y c (f i) := orderEmbOfFin_mem _ hd (e i)
  have nn := next_pos φ (Tuple.monotone_sort (fun i => ψ (Y (p i)))) (fun _ _ => w _ _)
  have estimate (i) : β - (if i ∈ linked Y f then 3*β-π else 0) < nextDist φ i :=
    have ne := inj.ne (step_ne i)
    have he : cos (nextDist φ i) * (rad ⟪Y c,Y (f (step i))⟫*rad ⟪Y c,Y (f i)⟫) =
        ⟪Y (f (step i)),Y (f i)⟫-⟪Y c,Y (f (step i))⟫*⟪Y c,Y (f i)⟫ :=
      by rw [next_cos, hp _ _ (hy.2 (f (step i))) (hy.2 (f i)),prodAt,add_sub_cancel_left,mul_comm]
    if h : i ∈ linked Y f then
      have h₁ := gap_small (sides g (H _)) (sides g (H _)) (g.cap _ _ ne).le he (nn i)
      by rw [if_pos h]; linarith only [h₁]
    else
      have h₁ : ⟪Y (f (step i)),Y (f i)⟫ < 0.475 :=
        lt_of_not_ge fun ht => h (mem_filter.mpr ⟨mem_univ _,mem_neighbors.mpr ⟨ne.symm,ht⟩⟩)
      by rw [if_neg h,sub_zero]; exact gap_large (sides g (H _)) (sides g (H _)) h₁ he (nn i)
  have hs : (6:ℝ)*β - (linked Y f).card*(3*β-π) < 2*π :=
    by simpa [sum_sub_distrib,← sum_filter,total,mul_sub] using
      sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin 6)) (fun i _ => estimate i)
  have hcard : 3 ≤ (linked Y f).card := le_of_not_gt fun lt =>
    have hh : ((linked Y f).card:ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ lt
    by linarith only [hs,mul_le_mul_of_nonneg_right hh (show 0 ≤ 3*β-π by linarith [β_lower])]
  ⟨f,inj,H,hcard⟩

/-- Each oriented facial triangle with initial vertex c is counted once
by its first outgoing ray. Inject the adjacent pairs into these rays. -/
theorem six_by_sort {E F : Type} {M : Map E F} (hy : admissible Y) (g : Gaps Y)
    (h : Contacts Y M) (fac : Facial Y M) (hc : h.atlas.degree c = 6) :
    3 ≤ (h.atlas.sectors c).card :=
  have ⟨f,inj,hadj,ct⟩ := three_links hy g ((h.atlas_degree c).symm.trans hc)
  let edges := (h.atlas.sectors c).image fun j => ({j,h.atlas.turn c j} : Finset Label)
  have sub (i) (hi : i ∈ linked Y f) : ({f i,f (step i)} : Finset Label) ∈ edges :=
    have hh : Adj Y (f (step i)) (f i) := (mem_filter.mp hi).2
    have put {a b} (t : h.atlas.Tri c a b) : ({a,b} : Finset Label) ∈ edges :=
      mem_image.mpr ⟨a,mem_filter.mpr ⟨Atlas.mem_nbr.mpr t.a.edge,b,t⟩,by rw [t.a.next]⟩
    (fac c _ _ (hadj _) hh (h.reverse (hadj _))).elim
      (fun t => by rw [pair_comm]; exact put (h.tri t))
      (fun t => put (h.tri t).rot.rot)
  have uniq {i j} (eq : ({f i,f (step i)} : Finset Label) = {f j,f (step j)}) : i = j :=
    have h₁ : f i ∈ ({f j,f (step j)} : Finset Label) := eq ▸ (by simp : f i ∈ ({f i,f (step i)} : Finset Label))
    have h₂ : f (step i) ∈ ({f j,f (step j)} : Finset Label) := eq ▸ (by simp : f (step i) ∈ ({f i,f (step i)} : Finset Label))
    (mem_insert.mp h₁).elim (fun e => inj e) fun e =>
      (mem_insert.mp h₂).elim
        (fun r => (no_pair i j (inj (mem_singleton.mp e)) (inj r)).elim)
        (fun r => ((step_ne i) (inj ((mem_singleton.mp r).trans (mem_singleton.mp e).symm))).elim)
  ct.trans ((card_le_card_of_injOn (fun i => ({f i,f (step i)} : Finset Label)) sub
    (fun _ _ _ _ eq => uniq eq)).trans card_image_le)

end T22.Drawing.Angle
