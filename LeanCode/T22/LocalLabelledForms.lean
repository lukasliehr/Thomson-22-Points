import T22.LocalLabelledRoot
import T22.LocalLabelledSum
import T22.LocalLabelledResidual
import T22.LocalLabelledFactors

/-! The polynomials checked in Section 8. The same share, root, and
zonal data occur throughout. Repeated labels automatically supply the
constant slot, its cross terms, and the same-endpoint quadratic terms. -/
noncomputable section
namespace T22.Labelled
open MvPolynomial Finset Matrix
open scoped RealInnerProductSpace

abbrev Uni := Polynomial ℝ
def plug (p : Uni) (u : Poly) : Poly := Polynomial.eval₂ C u p

theorem eval_plug (x : Vector3) (p : Uni) (u : Poly) :
    eval x (plug p u) = p.eval (eval x u) :=
  have h : (eval x).comp (C : ℝ →+* Poly) = RingHom.id ℝ := RingHom.ext fun c => eval_C c
  (Polynomial.hom_eval₂ p C (eval x) u).trans (by rw [h]; rfl)

def circle (u v w : Poly) : ℕ → Poly
  | 0 => 1
  | 1 => w-u*v
  | n+2 => 2*(w-u*v)*circle u v w (n+1) - ((1-u^2)*(1-v^2))*circle u v w n

theorem eval_circle (x : Vector3) (u v w : Poly) : ∀ n, eval x (circle u v w n) =
    Rank.Zonal.Q n (eval x u) (eval x v) (eval x w)
  | 0 => by simp [circle,Rank.Zonal.Q]
  | 1 => by simp [circle,Rank.Zonal.Q]
  | n+2 => by simp only [circle,Rank.Zonal.Q_step,map_mul,map_pow,map_sub,map_one,map_ofNat,
      eval_circle x u v w n,eval_circle x u v w (n+1)]

def legendre (x : Poly) : ℕ → Poly
  | 0 => 1
  | 1 => x
  | n+2 =>
    C (((n:ℝ)+2)⁻¹) *
      (C (2*n+3:ℝ) * x * legendre x (n+1) - C ((n:ℝ)+1) * legendre x n)

theorem eval_legendre (x : Vector3) (u : Poly) : ∀ n, eval x (legendre u n) =
    Rank.Zonal.P n (eval x u)
  | 0 => by simp [legendre,Rank.Zonal.P_zero]
  | 1 => by simp [legendre,Rank.Zonal.P_first]
  | n+2 => by
    simp only [legendre,map_mul,map_sub,eval_C,eval_legendre x u n,eval_legendre x u (n+1),
      ← Rank.Zonal.legendre_rec,inv_mul_cancel_left₀ (show (n:ℝ)+2 ≠ 0 by positivity)]

structure Data where
  nk : ℕ
  block : Label → Fin nk → Angular
  nz : ℕ
  Z : Fin nz → Matrix Label Label ℝ
  psd : ∀ l, (Z l).PosSemidef
  share : Label → Label → Label → Uni

namespace Data

def roots (D : Data) (Y : Config) (i j h : Label) : ℝ :=
  ∑ k, (D.block i k).value Y i k.val j h

def zonal (D : Data) (Y : Config) (i j : Label) : ℝ :=
  ∑ l, D.Z l i j * Rank.Zonal.P l.val ⟪Y i,Y j⟫

def shares (D : Data) (Y : Config) (i j h : Label) : ℝ :=
  (D.share i j h).eval ⟪Y i,Y j⟫

theorem roots_nonneg (D : Data) {Y : Config} (hy : admissible Y) (i : Label) :
    0 ≤ ∑ j, ∑ h, D.roots Y i j h :=
  calc
    0 ≤ ∑ k, ∑ j, ∑ h, (D.block i k).value Y i k.val j h :=
      sum_nonneg fun k _ => (D.block i k).nonneg hy i _
    _ = ∑ j, ∑ k, ∑ h, (D.block i k).value Y i k.val j h := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem zonal_nonneg (D : Data) {Y : Config} (hy : admissible Y) :
    0 ≤ ∑ i, ∑ j, D.zonal Y i j :=
  calc
    0 ≤ ∑ l, ∑ i, ∑ j, D.Z l i j * Rank.Zonal.P l.val ⟪Y i,Y j⟫ :=
      sum_nonneg fun l _ => Rank.Zonal.projection (D.psd l) hy.2 _
    _ = ∑ i, ∑ l, ∑ j, D.Z l i j * Rank.Zonal.P l.val ⟪Y i,Y j⟫ := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

def rootPoly (D : Data) (i j h : Label) (u v w : Poly) : Poly :=
  ∑ k, let A := D.block i k
       (∑ b, ∑ a, plug (A.feature j a) u * C (A.F a b) * plug (A.feature h b) v) *
         circle u v w k.val

def zonalPoly (D : Data) (i j : Label) (u : Poly) : Poly :=
  ∑ l, C (D.Z l i j) * legendre u l.val

theorem eval_rootPoly (D : Data) (Y : Config) (x : Vector3) (i j h : Label)
    {u v w : Poly} (hu : eval x u = ⟪Y i,Y j⟫) (hv : eval x v = ⟪Y i,Y h⟫)
    (hw : eval x w = ⟪Y j,Y h⟫) :
    eval x (D.rootPoly i j h u v w) = D.roots Y i j h := by
  simp only [rootPoly, roots, map_sum, map_mul, eval_C,eval_plug,eval_circle,hu,hv,hw,
    Angular.expand,Angular.phi]

theorem eval_zonalPoly (D : Data) (Y : Config) (x : Vector3) (i j : Label)
    {u : Poly} (hu : eval x u = ⟪Y i,Y j⟫) :
    eval x (D.zonalPoly i j u) = D.zonal Y i j := by
  simp only [zonalPoly,zonal,map_sum,map_mul,eval_C,eval_legendre,hu]

end Data
end T22.Labelled
