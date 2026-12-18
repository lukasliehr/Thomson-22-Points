import T22.RefSixSquares
import T22.MomentGram

/-! Positive four-point forms in the six product coordinates.
The mixed inner products use the pair order 01, 02, 03, 12, 13, 23.
The symmetric traceless form then appends 00, 11, 22, 33. -/
noncomputable section
namespace T22.Six
open Finset MvPolynomial Entry
open scoped RealInnerProductSpace

def form {m : ℕ} [NeZero m] (n : ℕ) (g : Fin m → Fin m → Entry) (a : Fin m → ℕ → ℕ) : Entry :=
  sumF fun i => sumF fun j => (dot 1 40 34 n (a i) (a j)).times (g i j)

theorem form_correct {m : ℕ} [NeZero m] {g : Fin m → Fin m → Entry} {x : Vector6}
    {K : Fin m → Fin m → ℝ} (hg : ∀ i j, ∃ p : Poly, Models params (g i j) p ∧ eval x p = K i j)
    (hk : Moment.Positive K) (n : ℕ) (a : Fin m → ℕ → ℕ) :
    ∃ p : Poly, Models params (form n g a) p ∧ 0 ≤ eval x p :=
  let G := fun i j => (hg i j).choose
  let f := fun i r => feature 1 40 34 (a i r)
  have hg' (i j : Fin m) : Models params (g i j) (G i j) ∧ eval x (G i j) = K i j :=
    (hg i j).choose_spec
  have h := Models.sumF (fun i => Models.sumF fun j =>
    (dot_correct 1 40 34 n (a i) (a j) (by decide) (by decide) (by decide)).times (hg' i j).1)
  have e (i j : Fin m) : eval x ((∑ r ∈ range n, f i r * f j r) * G i j) =
      ∑ r ∈ range n, eval x (f i r) * eval x (f j r) * K i j :=
    by simp only [map_mul,map_sum,(hg' i j).2,sum_mul]
  have hp := sum_nonneg (s := range n) fun r _ => hk (fun i => eval x (f i r))
  ⟨∑ i, ∑ j, (∑ r ∈ range n, f i r * f j r) * G i j,h,
   by rw [map_sum]
      simp only [map_sum,e]
      exact hp.trans_eq (sum_comm.trans (sum_congr rfl fun i _ => sum_comm))⟩

abbrev Kernel := Fin 4 → Fin 4 → Entry

def position (g : Kernel) (a : Fin 4 → ℕ → ℕ) : Entry := form 28 g a

theorem position_correct {g : Kernel} {x : Vector6} {X : Moment.Quad}
    (hg : ∀ i j, ∃ p : Poly, Models params (g i j) p ∧ eval x p = ⟪X i,X j⟫)
    (a : Fin 4 → ℕ → ℕ) :
    ∃ p : Poly, Models params (position g a) p ∧ 0 ≤ eval x p :=
  form_correct hg (Moment.positive_position X) 28 a

theorem pos_correct {g : Kernel} {x : Vector6} {X : Moment.Quad}
    (hg : ∀ i j, ∃ p : Poly, Models params (g i j) p ∧ eval x p = ⟪X i,X j⟫)
    (a : Fin 4 → ℕ → ℕ) :
    ∃ p : Poly, Models params (position g a) p ∧ 0 ≤ eval x p :=
  position_correct hg a

def edge : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def edgeDiag : Fin 10 → Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,0),(1,1),(2,2),(3,3)]

def compound (g : Kernel) (i j : Fin 6) : Entry :=
  let u := edge i
  let v := edge j
  ((g u.1 v.1).times (g u.2 v.2)).minus ((g u.1 v.2).times (g u.2 v.1))

def cmpd (g : Kernel) (a : Fin 6 → ℕ → ℕ) : Entry := form 42 (compound g) a

theorem cmpd_correct {g : Kernel} {x : Vector6} {X : Moment.Quad}
    (hg : ∀ i j, ∃ p : Poly, Models params (g i j) p ∧ eval x p = ⟪X i,X j⟫)
    (a : Fin 6 → ℕ → ℕ) :
    ∃ p : Poly, Models params (cmpd g a) p ∧ 0 ≤ eval x p :=
  form_correct (g := compound g)
    (fun i j =>
      let u := edge i
      let v := edge j
      let ⟨_,h₁,e₁⟩ := hg u.1 v.1
      let ⟨_,h₂,e₂⟩ := hg u.2 v.2
      let ⟨_,h₃,e₃⟩ := hg u.1 v.2
      let ⟨_,h₄,e₄⟩ := hg u.2 v.1
      ⟨_,(h₁.times h₂).minus (h₃.times h₄),by rw [map_sub,map_mul,map_mul,e₁,e₂,e₃,e₄]⟩)
    (Moment.positive_compound (fun i => X (edge i).1) (fun i => X (edge i).2)) 42 a

def traceless (g : Kernel) (i j : Fin 10) : Entry :=
  let u := edgeDiag i
  let v := edgeDiag j
  ((((g u.1 v.1).times (g u.2 v.2)).plus ((g u.1 v.2).times (g u.2 v.1))).times
    (rat 1 2)).minus (((g u.1 u.2).times (g v.1 v.2)).times (rat 1 3))

def tensor (g : Kernel) (a : Fin 10 → ℕ → ℕ) : Entry := form 70 (traceless g) a

theorem tensor_correct {g : Kernel} {x : Vector6} {X : Moment.Quad}
    (hg : ∀ i j, ∃ p : Poly, Models params (g i j) p ∧ eval x p = ⟪X i,X j⟫)
    (a : Fin 10 → ℕ → ℕ) :
    ∃ p : Poly, Models params (tensor g a) p ∧ 0 ≤ eval x p :=
  have hh : Models params (rat 1 2) (C (1/2 : ℝ)) :=
    (Models.rat _ _ (by decide : 0 < (2:ℕ))).congr (by norm_num)
  have ht : Models params (rat 1 3) (C (1/3 : ℝ)) :=
    (Models.rat _ _ (by decide : 0 < (3:ℕ))).congr (by norm_num)
  form_correct (g := traceless g)
    (fun i j =>
      let u := edgeDiag i
      let v := edgeDiag j
      let ⟨_,h₁,e₁⟩ := hg u.1 v.1
      let ⟨_,h₂,e₂⟩ := hg u.2 v.2
      let ⟨_,h₃,e₃⟩ := hg u.1 v.2
      let ⟨_,h₄,e₄⟩ := hg u.2 v.1
      let ⟨_,h₅,e₅⟩ := hg u.1 u.2
      let ⟨_,h₆,e₆⟩ := hg v.1 v.2
      ⟨_,(((h₁.times h₂).plus (h₃.times h₄)).times hh).minus ((h₅.times h₆).times ht),
         by simp only [map_sub,map_mul,map_add,eval_C,e₁,e₂,e₃,e₄,e₅,e₆,mul_one_div]; rfl⟩)
    (Moment.positive_traceless (fun i => X (edgeDiag i).1) (fun i => X (edgeDiag i).2)) 70 a

end T22.Six
