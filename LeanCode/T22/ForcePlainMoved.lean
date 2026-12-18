import T22.ForcePlainChamber
import T22.ForceBernOrderedBox

/-! Ordered chamber comparisons on the three sorted product ranges. -/
noncomputable section
namespace T22.ForcePlain
open ForceBern
open Two
open ForceCross (R det_swap det_rotate)

variable {w : Witness} {i j k : Index} {all : Bool}

variable {P : CAP.Bernstein.Params} {X Y d : ℕ}

theorem viaValue (hd : 0 < d) (hi : ∀ u v t : ℝ, (triple w i j k).val u v t = CAP.Bernstein.pEval P X u v t / (d:ℝ))
    {u v t : ℝ} (hx : Allowed i u) (hy : Allowed j v) (hz : Allowed k t)
    (hp : 0 ≤ CAP.Bernstein.pEval P X ((span i).coord u)
      ((span j).coord v) ((span k).coord t)) :
    0 ≤ plain w i j k u v t :=
  have h₀ := (div_nonneg hp (show (0:ℝ) ≤ d from (Nat.cast_pos.mpr hd).le)).trans_eq (hi _ _ _).symm
  by simpa only [triple_eq,(Span.param (T22.ForcePlain.width _) hx).2,
    (Span.param (T22.ForcePlain.width _) hy).2,(Span.param (T22.ForcePlain.width _) hz).2] using h₀

theorem ordered_eq (hd : 0 < d) (hi : ∀ u v t : ℝ, (triple w i i k).val u v t = CAP.Bernstein.pEval P X u v t / (d:ℝ))
    (hs : OrderSign all P X Y)
    (hc : ConeOK P Y d (span i) (span i) (span k)) :
    Ordered w i k all :=
  fun _ _ _ hu hv ht h₁ h₂ hh =>
    viaValue hd hi hu hv ht (hs.on_box hc hu hv ht h₁ h₂ hh)

theorem fixed_eq (hd : 0 < d) (hi : ∀ u v t : ℝ, (triple w i j k).val u v t = CAP.Bernstein.pEval P X u v t / (d:ℝ))
    (hs : Sign P X Y)
    (hc : ConeOK P Y d (span i) (span j) (span k)) :
    Valid w i j k :=
  fun _ _ _ hu hv ht hh =>
    let ⟨hw,wa,wb,wc,he⟩ := hc
    let ⟨hx,ex⟩ := Span.param wa hu
    let ⟨hy,ey⟩ := Span.param wb hv
    let ⟨hz,ez⟩ := Span.param wc ht
    viaValue hd hi hu hv ht
      (hs _ _ _ hx hy hz (negDet_le hw he (by rw [ex,ey,ez]; exact hh)))

end T22.ForcePlain
