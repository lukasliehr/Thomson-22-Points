import T22.ForceBridge
import T22.FaceMesh

/-! Two complete prices with weights shared by all 20 third points.
The smaller chord restriction may be imposed independently at either
endpoint, which is needed for pairs with no common contact. -/
open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace T22.Force

def mix (l h t x y : ℝ) := (h-t)*x + (t-l)*y
def point (a b : AnchorWitness) (l h t x y : ℝ) : ℝ :=
  mix l h t (a.point t x y) (b.point t x y)

structure Ready (w : AnchorWitness) (l h : ℝ) : Prop where
  complete : w.completion l h
  coefficient : -1/2 ≤ w.c
  symmetric : ∀ t ∈ Set.Icc l h, ∀ r s, w.lin t r s = w.lin t s r

def Row (l h d e : ℝ) : Prop :=
  ∃ a b : AnchorWitness, a.completion l h ∧ b.completion l h ∧
    ∀ t ∈ Set.Icc l h, ∀ r ∈ Set.Icc (-1) e, ∀ s ∈ Set.Icc (-1) e,
      r ≤ d ∨ s ≤ d → (r+s)^2 ≤ 2+2*t → (r-s)^2 ≤ 2-2*t →
      0 < point a b l h t r s

theorem mix_pos {l h t x y : ℝ} (hlh : l < h) (ht : t ∈ Set.Icc l h)
    (hx : 0 < x) (hy : 0 < y) : 0 < mix l h t x y :=
  ht.1.eq_or_lt.elim
    (fun he => by subst t; simpa [mix] using mul_pos (sub_pos.mpr hlh) hx)
    (fun he => add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le)
      (mul_pos (sub_pos.mpr he) hy))

theorem Ready.swap {w : AnchorWitness} {l h t : ℝ}
    (hw : Ready w l h) (ht : t ∈ Set.Icc l h) (r s : ℝ) :
    w.point t r s = w.point t s r := by
  rw [AnchorWitness.point, AnchorWitness.point, hw.symmetric t ht r s]
  ring

theorem Ready.coef {w : AnchorWitness} {l h t : ℝ}
    (hw : Ready w l h) (hl : -1 < l) (hh : h < 1) (ht : t ∈ Set.Icc l h) :
    0 ≤ 1 + w.c * (1 + t) := by
  linarith only [mul_le_mul_of_nonneg_right hw.coefficient (by linarith [ht.1] : 0 ≤ 1+t),ht.2,hh]

theorem of_price {a b : AnchorWitness} {l h d e x y f : ℝ}
    (hl : -1 < l) (hh : h < 1) (hlh : l < h) (he : e < 1)
    (ha : Ready a l h) (hb : Ready b l h)
    (hf : (2-2*l)*f^2 ≤ 1) (hd : x^2 ≤ 2-2*d) (hd' : y^2 ≤ 2-2*e)
    (hp : ∀ u ∈ Set.Icc x 2, ∀ v ∈ Set.Icc y 2, ∀ t ∈ Set.Icc l h, checkSide u v t ≤ 0 →
      0 ≤ mix l h t (price a l f u v t) (price b l f u v t)) :
    Row l h d e :=
  ⟨a,b,ha.complete,hb.complete,fun t ht r hr s hs hc hsum hdiff =>
    have direct (r s : ℝ) (hr : r ∈ Set.Icc (-1) e) (hs : s ∈ Set.Icc (-1) e)
        (hc : r ≤ d) (hsum : (r+s)^2 ≤ 2+2*t) (hdiff : (r-s)^2 ≤ 2-2*t) :
        0 < point a b l h t r s :=
      let u := √(2-2*r)
      let v := √(2-2*s)
      have hu := hr.2.trans_lt he
      have hv := hs.2.trans_lt he
      let ⟨h₁,e₁⟩ := chord_mem (show r ∈ Set.Icc (-1:ℝ) r from ⟨hr.1, le_rfl⟩) hu (show x^2 ≤ 2-2*r from by linarith [hd,hc])
      let ⟨h₂,e₂⟩ := chord_mem hs he hd'
      have h₀ := hp u h₁ v h₂ t ht (by
        rw [checkSide, e₁, e₂]
        exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hsum) (sub_nonneg.mpr hdiff)))
      have hA := price_le a l f r s t ht.1 (ht.2.trans_lt hh) hu hv hf (ha.coef hl hh ht)
      have hB := price_le b l f r s t ht.1 (ht.2.trans_lt hh) hu hv hf (hb.coef hl hh ht)
      have hm := mix_pos hlh ht (sub_pos.mpr hA) (sub_pos.mpr hB)
      pos_of_mul_pos_right (show 0 < u^3*v^3 * point a b l h t r s from by
        dsimp only [mix,point,u,v] at *
        linarith only [hm,h₀]) (by positivity)
    hc.elim (fun e => direct r s hr hs e hsum hdiff) fun e =>
      have h := direct s r hs hr e ((add_comm r s) ▸ hsum)
        ((sub_sq_comm s r).trans_le hdiff)
      by simpa only [point, ha.swap ht s r, hb.swap ht s r] using h⟩

end T22.Force
