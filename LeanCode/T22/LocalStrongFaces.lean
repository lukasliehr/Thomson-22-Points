import T22.LocalStrongZonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Sum the corrected three-edge comparisons. Opposite occurrences of
each edge receive opposite cubic shares. All sums use ordered labels. -/
namespace T22.Strong
open Real Finset Rank Rank.Labels
open scoped RealInnerProductSpace
noncomputable section

def face (q : ℕ) (i j k : Label) :=
  edge q i j && edge q i k && edge q j k

def angle (x y z : ℝ) := arccos ((x-y*z)/(√(1-y^2)*√(1-z^2)))

def corner (Y : Config) (i j k : Label) :=
  angle ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫

def Angles (q : ℕ) (Y : Config) : Prop :=
  ∀ k, (∑ i, ∑ j, if face q i j k then corner Y i j k else 0) = 4*π

def orient (k l : Label) : ℝ := if l < k then 1 else if k < l then -1 else 0
def sign (q : ℕ) (i j k : Label) := ∑ l, if face q i j l then orient k l else 0

theorem orient_neg (k l : Label) : orient l k = -orient k l :=
  (lt_trichotomy k l).elim (fun h => by simp [orient,h,h.asymm])
    (fun h => h.elim (fun e => by simp [orient,e]) (fun h => by simp [orient,h,h.asymm]))

theorem cancel_sign (q : ℕ) (i j : Label) :
    ∑ k, (if face q i j k then sign q i j k else 0) = 0 :=
  let f := fun k l => if face q i j k then (if face q i j l then orient k l else 0) else 0
  have he (k l : Label) : f l k = -f k l := by
    simp only [f, orient_neg k l]
    split_ifs <;> simp
  have hz : (∑ k, ∑ l, f k l) = -(∑ k, ∑ l, f k l) := calc
    _ = ∑ k, ∑ l, f l k := sum_comm
    _ = ∑ k, ∑ l, -f k l := sum_congr rfl fun k _ => sum_congr rfl fun l _ => he k l
    _ = _ := by simp only [sum_neg_distrib]
  have h0 : ∑ k, ∑ l, f k l = 0 := by linarith only [hz]
  have hf (k : Label) : (∑ l, f k l) = if face q i j k then sign q i j k else 0 := by
    cases h : face q i j k <;> simp [f,sign,h]
  (sum_congr rfl fun k _ => (hf k).symm).trans h0

theorem common_faces {q : ℕ} (h : ValidCounts q) (i j : Label) (e : edge q i j = true) :
    (univ.filter (fun k => face q i j k = true)).card = 2 :=
  have hne : i ≠ j := fun eq => by simp [eq,edge_diag] at e
  have hc : common q i j = 2 := (lt_or_gt_of_ne hne).elim (h.adj i j · e)
    (fun g => (common_swap _ _ _).trans (h.adj j i g ((edge_swap q i j).symm.trans e)))
  have he : univ.filter (fun k => face q i j k = true) = neighbors q i ∩ neighbors q j := by
    ext k
    simp [face, e, neighbors]
  (congrArg card he).trans ((common_card q i j).trans hc)

abbrev Terms := Label → Label → Label → ℝ
def total (f : Terms) : ℝ := ∑ i, ∑ j, ∑ k, f i j k

theorem cyclic (f : Terms) : total (fun i j k => f j k i) = total f :=
  rotate_sum f |>.symm

theorem cyclic_sum (f : Terms) (h : ∀ i j k, 0 ≤ f i j k + f j k i + f k i j) :
    0 ≤ total f :=
  have hp : 0 ≤ total (fun i j k => f i j k + f j k i + f k i j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => h i j k
  have h₁ := cyclic f
  have h₂ := cyclic (fun i j k => f j k i)
  by simp only [total, sum_add_distrib] at *; linarith only [h₁,h₂,hp]

namespace Leaf
variable (L : Leaf) (Y : Config) (q : ℕ)

def share (i j : Label) (x : ℝ) : ℝ :=
  let c := fun p => (CAP.slot 32 L.shares (3*index (min i j) (max i j)+p) : ℝ) - 2147483648
  let u := (x-0.635)/0.16
  c 0*u + c 1*(2*u^2-1) + c 2*u*(4*u^2-3)

def edgeTerm (i j k : Label) :=
  if face q i j k then L.residual Y (min i j) (max i j) else 0

def transfer (i j k : Label) :=
  (if face q i j k then sign q i j k else 0) * (2^27 * L.share i j ⟪Y i,Y j⟫)

def turn (i j k : Label) :=
  2^27 * L.mulAngle k * (if face q i j k then corner Y i j k else 0)

def term (i j k : Label) := L.edgeTerm Y q i j k + L.transfer Y q i j k + L.turn Y q i j k

theorem transfer_cancel : total (L.transfer Y q) = 0 :=
  sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
    simp only [transfer, ← sum_mul, cancel_sign, zero_mul]

theorem turn_sum (ha : Angles q Y) : total (L.turn Y q) = 2^27 * 4 * π * ∑ k, L.mulAngle k :=
  calc
    _ = ∑ k, ∑ i, ∑ j, L.turn Y q i j k := rotate_sum _
    _ = ∑ k, 2^27 * 4 * π * L.mulAngle k :=
      sum_congr rfl fun k _ => by
        simp only [turn, ← Finset.mul_sum]
        rw [ha k]
        ring
    _ = _ := (mul_sum _ _ _).symm

theorem edge_sum (hv : ValidCounts q) :
    total (L.edgeTerm Y q) = 4 * pairs (fun i j => if edge q i j then L.residual Y i j else 0) :=
  let f := fun i j => if edge q i j then L.residual Y (min i j) (max i j) else 0
  have he (i j : Label) : (∑ k, L.edgeTerm Y q i j k) = 2*f i j := by
    cases h : edge q i j
    · simp [edgeTerm, f, face, h]
    · rw [show (∑ k, L.edgeTerm Y q i j k) =
         ∑ _k ∈ univ.filter (fun k => face q i j k = true), L.residual Y (min i j) (max i j)
           from (sum_filter _ _).symm, sum_const, common_faces hv i j h]
      simp [f,h]
  have hsymm (i j : Label) : f i j = f j i := by
    simp only [f, edge_swap q i j, min_comm i j, max_comm i j]
  have hd : ∑ i, f i i = 0 := by simp [f,edge_diag]
  have hf : pairs f = pairs (fun i j => if edge q i j then L.residual Y i j else 0) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      if h : i < j then by simp [f,h,min_eq_left h.le,max_eq_right h.le] else by simp [h]
  by simp only [total,he,← mul_sum,split_sum f hsymm,hd,hf]; ring
end Leaf
end
end T22.Strong
