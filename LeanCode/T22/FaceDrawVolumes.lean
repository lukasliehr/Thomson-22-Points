import T22.FaceDrawSigns

/-! Convert the signed determinant identities into exact Boolean tests. -/
noncomputable section
namespace T22.FaceDraw

theorem mix_minus {a b c d e f : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (h : a*b-c*d-e*f = 0) :
    mixed (pos a == pos b) (!(pos c == pos d)) (!(pos e == pos f)) := by
  have hm := balance (mul_ne_zero ha hb) (neg_ne_zero.mpr (mul_ne_zero hc hd))
    (neg_ne_zero.mpr (mul_ne_zero he hf)) (by linarith)
  simpa only [pos_neg (mul_ne_zero hc hd),pos_neg (mul_ne_zero he hf),pos_mul ha hb,
    pos_mul hc hd,pos_mul he hf] using hm

theorem mix_mid {a b c d e f : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (h : a*b-c*d+e*f = 0) :
    mixed (pos a == pos b) (!(pos c == pos d)) (pos e == pos f) := by
  have hm := balance (mul_ne_zero ha hb) (neg_ne_zero.mpr (mul_ne_zero hc hd))
    (mul_ne_zero he hf) (by linarith)
  simpa only [pos_neg (mul_ne_zero hc hd),pos_mul ha hb,pos_mul hc hd,pos_mul he hf] using hm

theorem mix_plus {a b c d e f : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (h : a*b+c*d+e*f = 0) :
    mixed (pos a == pos b) (pos c == pos d) (pos e == pos f) := by
  have hm := balance (mul_ne_zero ha hb) (mul_ne_zero hc hd) (mul_ne_zero he hf) h
  simpa only [pos_mul ha hb,pos_mul hc hd,pos_mul he hf] using hm

theorem guard_winding (o x y a b : V)
    (hD : vol o a b ≠ 0) (hV : vol o x y ≠ 0)
    (hA : vol o x b ≠ 0) (hB : vol o a x ≠ 0)
    (hC : vol o y b ≠ 0) (hF : vol o a y ≠ 0)
    (hR : vol x a b ≠ 0) (hS : vol y a b ≠ 0)
    (hX : vol a x y ≠ 0) (hY : vol b x y ≠ 0)
    (h : ¬(pos (vol x a b) ≠ pos (vol y a b) ∧
      pos (vol x a b) = pos (vol b x y) ∧ pos (vol y a b) = pos (vol a x y))) :
    cone (pos (vol o a b)) (pos (vol o x b)) (pos (vol o a x)) (pos (vol x a b)) -
      cone (pos (vol o a b)) (pos (vol o y b)) (pos (vol o a y)) (pos (vol y a b)) =
    spoke (pos (vol o x y)) (!(pos (vol o a x))) (!(pos (vol o a y))) (pos (vol a x y)) -
      spoke (pos (vol o x y)) (pos (vol o x b)) (pos (vol o y b)) (pos (vol b x y)) :=
  winding_table _ _ _ _ _ _ _ _ _ _
    (mix_minus hA hF hB hC hD hV (pluecker o x y a b))
    (mix_minus hB hS hF hR hX hD (dual₁ o x y a b))
    (mix_minus hC hR hA hS hY hD (dual₂ o x y a b))
    (mix_plus hA hX hB hY hV hR (dual₃ o x y a b))
    (mix_plus hC hX hF hY hV hS (dual₄ o x y a b))
    h

end T22.FaceDraw
