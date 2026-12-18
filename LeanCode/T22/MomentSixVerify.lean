import T22.MomentSixCheck

/-! Soundness of the exceptional-row four-label comparison. The
aggregation budget is in doubled energy units. -/
noncomputable section
namespace T22.Moment.QuadCharge
open T22.Six MvPolynomial

variable {x : Vector6} {A : Quad}

theorem old_value (hx : Cube x) (j : Fin 6) : ∃ u, Value x (old j) u ∧ |u| ≤ 1 := by
  unfold old
  split
  · refine ⟨_,((Value.rat 69446 69805 (by decide)).times
      (Value.var j)).minus (Value.rat 359 69805 (by decide)),?_⟩
    have h := abs_le.mp (hx j)
    norm_num
    apply abs_le.mpr
    constructor
    <;> linarith only [h.1,h.2]
  · exact ⟨_,Value.var j,hx j⟩

theorem ends_pos (hx : Cube x) (j : Fin 6) : NN x (endsWeight j) :=
  let ⟨u,hu,ha⟩ := old_value hx j
  (Value.one.minus (hu.power 2)).nn
    (sub_nonneg.mpr ((sq_abs u).symm.trans_le (pow_le_one₀ (abs_nonneg _) ha)))

theorem corner_pos (hx : Cube x) (i : Fin 12) : NN x (cornerWeight i) := by
  obtain ⟨u,hu,ha⟩ := old_value hx (Fin.ofNat 6 (i.val/2))
  unfold cornerWeight
  split
  · exact (Value.one.minus hu).nn (sub_nonneg.mpr (abs_le.mp ha).2)
  · exact (Value.one.plus hu).nn (by linarith only [(abs_le.mp ha).1])

theorem positive_nn (h : Domain x A) (w : Witness) : NN x (positive w) := by
  unfold positive
  apply NN.plus
  · apply NN.plus
    · apply NN.plus
      · exact NN.square 2 28 (by decide) _
      · exact NN.sumF fun j => (ends_pos h.cube j).times (NN.square 1 7 (by decide) _)
    · exact ((Value.rat w.sideMass (2^52) (by decide)).nn (by positivity)).times h.sign
  · apply NN.plus
    · apply NN.plus
      · exact cmpd_correct (X:=A) h.rep _
      · exact NN.sumF fun i => (corner_pos h.cube i).times (position_correct (X:=A) h.rep _)
    · exact tensor_correct (X:=A) h.rep _

theorem three_value (t : Terms) : Value x (three t)
    ((val3 t.a (x 0) (x 1) (x 3) + val3 t.b (x 0) (x 2) (x 4)) +
     (val3 t.c (x 1) (x 2) (x 5) + val3 t.d (x 3) (x 4) (x 5))) :=
  ((tri_eq t.a 0 1 3).plus (tri_eq t.b 0 2 4)).plus
    ((tri_eq t.c 1 2 5).plus (tri_eq t.d 3 4 5))

theorem approved_bound {a : Entry} {u : ℝ} (hv : Value x a u)
    (ha : approved a = true) (hx : Cube x) : -(3:ℝ)/10000000 ≤ u := by
  have ⟨hd,hs⟩ := Bool.and_eq_true_iff.mp ha
  have hs' : -(3:ℝ)*a.den ≤ 10000000 * (Digits.score params.W params.slots a.num : ℝ) := by
    exact_mod_cast of_decide_eq_true hs
  obtain ⟨p,hp,rfl⟩ := hv
  have h := Digits.bound hp Six.sound hd hx
  have hn : 0 < (a.den:ℝ) := Nat.cast_pos.mpr hp.1
  exact le_of_mul_le_mul_left (by linarith only [h,hs']) hn

theorem verified_frame {Y : Config} (hy : Assumptions Y) (r : Frame)
    (hr : r.valid = true) {t : Terms} {w : Witness}
    (hw : approved (loss t w) = true) :
    ((r.tickets t).map (readTicket Y)).sum ≤ 3/10000000 := by
  have h := domain hy hr
  obtain ⟨p,hp,he⟩ := positive_nn h w
  have hp' : Value (r.vars Y) (positive w) (eval (r.vars Y) p) := ⟨p,hp,rfl⟩
  have v := ((Value.rat w.rank (2^42) (by decide)).times (det_zero h.rep)).minus hp'
  have b := approved_bound (v.minus (three_value t)) hw h.cube
  rw [mul_zero,zero_sub] at b
  simp only [Frame.tickets,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    readTicket,← add_assoc]
  change val3 t.a (r.vars Y 0) (r.vars Y 1) (r.vars Y 3) +
    val3 t.b (r.vars Y 0) (r.vars Y 2) (r.vars Y 4) +
    val3 t.c (r.vars Y 1) (r.vars Y 2) (r.vars Y 5) +
    val3 t.d (r.vars Y 3) (r.vars Y 4) (r.vars Y 5) ≤ _
  linarith only [he,b]

theorem verified_panel {Y : Config} (hy : Assumptions Y) (p : Panel)
    (hp : p.first.valid && p.second.valid) (h : Verified p) :
    (p.tickets.map (readTicket Y)).sum ≤ 6/10000000 := by
  have ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨w,hw⟩ := h
  rw [Panel.tickets,List.map_append,List.sum_append]
  exact (add_le_add (verified_frame hy _ h₁ hw) (verified_frame hy _ h₂ hw)).trans (by norm_num)

end T22.Moment.QuadCharge
