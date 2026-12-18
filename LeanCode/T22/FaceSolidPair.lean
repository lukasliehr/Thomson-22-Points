import T22.FaceSolidSquare
import T22.RefStrongComparison

/-! Check the individual contribution of a pair after subtracting
all its rooted, zonal and shared terms. The square table is reused by
the two images of each edge or nonedge. -/
noncomputable section
namespace T22.Labelled.Seal.Solid
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open CAP.ThreePoint Unordered
open scoped RealInnerProductSpace

structure Book where
  rows : List (List ℕ)
  refs : ℕ
  corrections : List (List ℕ)
  credits : ℕ

namespace Book

variable (a : Book) (g : Case)

def num (i j : Label) := 22*(min i j).val+(max i j).val
def ref (i j : Label) := CAP.slot 8 a.refs (num i j)
def row (i j : Label) := pick a.rows (a.ref i j % 128)
def mult (i j : Label) := a.ref i j / 128 + 1
def correction (i j : Label) := pick a.corrections (num i j)
def raw (i j : Label) := CAP.slot 128 a.credits (num i j)
def fee (i j : Label) : ℝ := (a.raw i j : ℝ) / 10^30
theorem fee_swap (i j : Label) : a.fee i j = a.fee j i :=
  by simp only [fee,raw,num,min_comm i j,max_comm i j]

def bill (i j : Label) : Entry :=
  let b := tag g.q i j
  let t := point b
  let k := g.kAt i j t (variableAt pairLayout 0)
  (((price b).minus k).minus (support b (a.row i j) (a.mult i j))).minus (rat (a.raw i j) (10^30))

def checked (i j : Label) := Case.precise (a.bill g i j) (a.correction i j) 0 0

theorem bill_eq (ok : validStore g.rows = true) {i j : Label} (h : i ≠ j) :
    let b := tag g.q i j
    Models pairLayout (a.bill g i j)
      (poly b - g.forms.pairPoly Case.Zero i j ((seg b).prod.affine 0)
        - supportPoly b (a.row i j) (a.mult i j) - C (a.fee i j)) :=
  have hx : g.Good pairLayout i j (variableAt pairLayout 0) ((segment g.q i j).prod.affine 0) :=
    (Models.variableAt _).congr (by rw [Case.norm,if_neg h,norm_affine])
  have hz := g.kAt_eq ok (point_eq _) hx
  have fee : Models pairLayout (rat (a.raw i j) (10^30)) (C (a.fee i j)) :=
    (Models.rat _ _ (by norm_num : 0 < (10:ℕ)^30)).congr
      (by simp only [Book.fee,Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast])
  (((price_eq _).minus hz).minus (support_eq _ _ _)).minus fee

def Value (Y : Config) (i j : Label) : Prop :=
  K (g.forms.roots Y) (g.forms.shares Y) (g.forms.zonal Y) (extras Case.Zero Y) i j +
    a.fee i j ≤ 2 * ‖Y i - Y j‖⁻¹

theorem valid (ok : validStore g.rows = true) {Y : Config} (ha : admissible Y)
    (hi : InBox (fun i j => (segment g.q i j).prod) Y)
    {i j : Label} (h : i ≠ j) (hp : a.checked g i j = true) : a.Value g Y i j := by
  let b := tag g.q i j
  let s := (seg b).prod
  let t := ⟪Y i,Y j⟫
  let d := ‖Y i - Y j‖
  let x : Vector3 := fun _ => s.coord t
  have hX : Cube x := fun _ => s.cube (hi i j h)
  have he : eval x (s.affine 0) = t := s.eval_affine rfl
  have hd : 0 < d :=
    (seg b).dist.positive.trans_le ((seg b).dist.mem ha (hi i j h)).1
  have hs : d^2 = 2 - 2 * eval x ((seg b).prod.affine 0) :=
    by rw [he];exact chord_sq ha i j
  have hb : b ≤ 4 := min_le_left _ _
  have upper := price_bound hb hX hd hs
  have paid := Case.precise_lower (a.bill_eq g ok h) hp hX
  have hn := support_nonnegative hX b (a.row i j) (a.mult i j)
  simp only [Nat.cast_zero,zero_div,zero_mul,neg_zero,map_sub,eval_C] at paid
  have ep := g.forms.eval_pairPoly Case.Zero ha x i j he
  unfold Value
  rw [← ep]
  linarith only [paid,hn,upper]

theorem flip (Y : Config) (i j : Label) (h : a.Value g Y i j) : a.Value g Y j i :=
  have hd : diagonal (g.forms.roots Y) i j = diagonal (g.forms.roots Y) j i :=
    by unfold diagonal;ring
  have hs (k : Label) : (if i ≠ k ∧ j ≠ k then g.forms.shares Y i j k else 0) =
      (if j ≠ k ∧ i ≠ k then g.forms.shares Y j i k else 0) :=
    by simp only [and_comm,g.swap_share Y i j k]
  have he : extras Case.Zero Y i j = extras Case.Zero Y j i := by simp [extras,Case.Zero]
  by simpa only [Value,K,allocated,hs,hd,zonal_swap g.forms Y i j,he,a.fee_swap i j,
       norm_sub_rev (Y i) (Y j)] using h

end Book
end T22.Labelled.Seal.Solid
