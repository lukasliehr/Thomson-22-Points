import T22.PriceFan

/-! Extend the azimuth wrap argument of LocalStrongArc to all completed
vertices, including insertions. The fan property excludes further spokes. -/
noncomputable section
namespace T22.Price.Fan
open Real Finset FaceDraw Drawing Drawing.Angle Rank.Labels Strong Strong.Polar
open scoped RealInnerProductSpace Classical

variable {Y : Config} {q : ℕ} {k i j m : Fin 22}

theorem wrap (s : Census.State Y q) (f : Price.Fan Y q) (c : Chart Y k)
    (h : face q k i j = true)
    (hm : edge q k m = true) (hl : ∀ u, edge q k u = true → c.φ m ≤ c.φ u)
    (hv : 0 < vol (Y k) (Y i) (Y j)) :
    c.φ j < c.φ i ↔ j = m :=
  let ⟨t,hij⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp t
  ⟨fun h' => Classical.byContradiction fun hjm =>
    have hmj := (hl j hj).lt_of_ne (distinct_edge s c hm hj (Ne.symm hjm))
    have hit := inc_lt (c.width j i) ((sin_edge s c hi hj).mp hv)
    have e : c.φ j-c.φ i + 2*π < π := by simpa [incr,h'] using hit
    have a : 0 < sin (c.φ m - c.φ i) :=
      (sin_pos_of_pos_of_lt_pi
        (show 0 < c.φ m - c.φ i + 2*π by linarith only [c.width i m])
        (by linarith only [hmj,e])).trans_eq (sin_add_two_pi _)
    have b := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hmj)
      (show c.φ j-c.φ m < π by linarith only [c.width i m,e])
    f.sector h hm hv ((sin_edge s c hi hm).mpr a) ((sin_edge s c hm hj).mpr b),
   fun hjm => (hjm.symm ▸ hl i hi : c.φ j ≤ c.φ i).lt_of_ne
     (distinct_edge s c hj hi (different hij).symm)⟩

theorem corner_arc (s : Census.State Y q) (f : Price.Fan Y q) (c : Chart Y k)
    (h : face q k i j = true)
    (hm : edge q k m = true) (hl : ∀ u, edge q k u = true → c.φ m ≤ c.φ u)
    (hv : 0 < vol (Y k) (Y i) (Y j)) :
    Strong.corner Y i j k = c.φ j-c.φ i + if j = m then 2*π else 0 :=
  let ⟨t,_⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp t
  have hit := inc_lt (c.width j i) ((sin_edge s c hi hj).mp hv)
  have hp := mul_pos (positive (clip s hi)) (positive (clip s hj))
  have hc : (⟪Y i,Y j⟫ - ⟪Y k,Y i⟫ * ⟪Y k,Y j⟫) /
      (rad ⟪Y k,Y i⟫ * rad ⟪Y k,Y j⟫) = cos (incr (c.φ i) (c.φ j)) := by
    rw [c.coslaw i j,prodAt,add_sub_cancel_left,mul_div_cancel_left₀ _ hp.ne',incr]
    split <;> simp
  have h₀ := inc_pos (c.width i j)
  have h₁ := arccos_cos h₀ hit.le
  have he := wrap s f c h hm hl hv
  by
    rw [Strong.corner,Strong.angle,real_inner_comm (Y k) (Y i),real_inner_comm (Y k) (Y j)]
    unfold rad at hc
    rw [hc,h₁,incr,if_congr he rfl rfl]

end T22.Price.Fan
