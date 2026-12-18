import T22.RefSixTriangle

/-! Fixed-rank factorizations use only r columns for every block.
Symmetry still removes every strict upper triangle entry. -/

noncomputable section
namespace T22.Six.Low
open Finset MvPolynomial Entry Tri
variable {m : ℕ}

def innerPoly (w e r : ℕ) (a : Fin m → ℕ → ℕ) (i j : Fin m) : Poly :=
  ∑ k ∈ range r, feature 1 w e (a i k) * feature 1 w e (a j k)

theorem inner_symm (w e r : ℕ) (a : Fin m → ℕ → ℕ) (i j : Fin m) :
    innerPoly w e r a i j = innerPoly w e r a j i :=
  sum_congr rfl fun _ _ => mul_comm _ _

def innerEntry (w e r : ℕ) (a : Fin m → ℕ → ℕ) (i j : Fin m) : Entry :=
  dot 1 w e r (a i) (a j)

theorem inner_model (w e r : ℕ) (hw : 1 ≤ w) (hu : w ≤ 480) (a : Fin m → ℕ → ℕ)
    (i j : Fin m) :
    Models params (innerEntry w e r a i j) (innerPoly w e r a i j) :=
  dot_correct _ _ _ _ _ _ (by decide) hw hu

theorem positive {x : Vector6} {K : Fin m → Fin m → ℝ} (hk : Moment.Positive K)
    (w e r : ℕ) (a : Fin m → ℕ → ℕ) :
    0 ≤ ∑ i, ∑ j, eval x (innerPoly w e r a i j) * K i j :=
  have hp := sum_nonneg (s := range r) fun k _ =>
    hk (fun i => eval x (feature 1 w e (a i k)))
  by simp only [innerPoly,map_sum,map_mul,sum_mul]
     exact hp.trans_eq (sum_comm.trans (sum_congr rfl fun i _ => sum_comm))

def lower (g : Fin m → Fin m → Entry) (w e r : ℕ) (a : Fin m → ℕ → ℕ) (i j : Fin m) :=
  if j < i then (integer 2).times ((innerEntry w e r a i j).times (g i j))
  else if j = i then (innerEntry w e r a i j).times (g i j)
  else integer 0

variable [NeZero m]

def matrix (g : Fin m → Fin m → Entry) (w e r : ℕ) (a : Fin m → ℕ → ℕ) : Entry :=
  sumF fun i => sumF fun j => lower g w e r a i j

theorem matrix_correct {g : Fin m → Fin m → Entry} {x : Vector6} {K : Fin m → Fin m → ℝ}
    (hg : ∀ i j, ∃ p : Poly, Models params (g i j) p ∧ eval x p = K i j)
    (hk : Moment.Positive K) (hs : ∀ i j, K i j = K j i)
    (w e r : ℕ) (hw : 1 ≤ w) (hu : w ≤ 480) (a : Fin m → ℕ → ℕ) :
    ∃ p : Poly, Models params (matrix g w e r a) p ∧ 0 ≤ eval x p :=
  let f := fun i j => eval x (innerPoly w e r a i j) * K i j
  have hf (i j) : f i j = f j i := by simp only [f,inner_symm w e r a i j,hs i j]
  have h (i j) : ∃ p : Poly, Models params (lower g w e r a i j) p ∧ eval x p = half f i j :=
    let ⟨p,hp,he⟩ := hg i j
    if h : j < i then
      ⟨_, by rw [lower,if_pos h]; exact Models.two.times ((inner_model w e r hw hu a i j).times hp),
       by rw [half,if_pos h,map_mul,map_mul,map_ofNat,he]⟩
    else if z : j = i then
      ⟨_, by rw [lower,if_neg h,if_pos z]; exact (inner_model w e r hw hu a i j).times hp,
       by rw [half,if_neg h,if_pos z,map_mul,he]⟩
    else ⟨0,by rw [lower,if_neg h,if_neg z]; exact Models.zero,
      by rw [half,if_neg h,if_neg z,map_zero]⟩
  let F := fun i j => (h i j).choose
  have hv (i j) : Models params (lower g w e r a i j) (F i j) ∧ eval x (F i j) = half f i j :=
    (h i j).choose_spec
  ⟨∑ i, ∑ j, F i j,Models.sumF (fun i => Models.sumF fun j => (hv i j).1),
    by simp only [map_sum,(hv _ _).2,half_total f hf]
       exact positive hk w e r a⟩

end T22.Six.Low

namespace T22.Six
open MvPolynomial
open scoped RealInnerProductSpace

def positionLow (g : Kernel) (w e r : ℕ) (a : Fin 4 → ℕ → ℕ) : Entry := Low.matrix g w e r a
def cmpdLow (g : Kernel) (w e r : ℕ) (a : Fin 6 → ℕ → ℕ) : Entry := Low.matrix (compound g) w e r a

theorem positionLow_correct {g : Kernel} {x : Vector6} {X : Moment.Quad}
    (hg : ∀ i j, ∃ p : Poly, Models params (g i j) p ∧ eval x p = ⟪X i,X j⟫)
    (w e r : ℕ) (hw : 1 ≤ w) (hu : w ≤ 480) (a : Fin 4 → ℕ → ℕ) :
    ∃ p : Poly, Models params (positionLow g w e r a) p ∧ 0 ≤ eval x p :=
  Low.matrix_correct hg (Moment.positive_position X)
    (fun _ _ => real_inner_comm _ _) w e r hw hu a

theorem cmpdLow_correct {g : Kernel} {x : Vector6} {X : Moment.Quad}
    (hg : ∀ i j, ∃ p : Poly, Models params (g i j) p ∧ eval x p = ⟪X i,X j⟫)
    (w e r : ℕ) (hw : 1 ≤ w) (hu : w ≤ 480) (a : Fin 6 → ℕ → ℕ) :
    ∃ p : Poly, Models params (cmpdLow g w e r a) p ∧ 0 ≤ eval x p :=
  Low.matrix_correct (g := compound g)
    (fun i j =>
      let u := edge i
      let v := edge j
      let ⟨_,h₁,e₁⟩ := hg u.1 v.1
      let ⟨_,h₂,e₂⟩ := hg u.2 v.2
      let ⟨_,h₃,e₃⟩ := hg u.1 v.2
      let ⟨_,h₄,e₄⟩ := hg u.2 v.1
      ⟨_,(h₁.times h₂).minus (h₃.times h₄),by rw [map_sub,map_mul,map_mul,e₁,e₂,e₃,e₄]⟩)
    (Moment.positive_compound (fun i => X (edge i).1) (fun i => X (edge i).2))
    (fun i j => by simp only [real_inner_comm,mul_comm]) w e r hw hu a

end T22.Six
