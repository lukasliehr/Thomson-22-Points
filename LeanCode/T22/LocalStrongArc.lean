import T22.LocalStrongPolar

/-! The branch cut is crossed precisely by the triangle ending at the
least azimuth. A ray in its interior would contradict the faciality test. -/
namespace T22.Strong.Polar
open Real Finset FaceDraw Drawing Drawing.Angle Rank.Labels
open scoped RealInnerProductSpace
noncomputable section

variable {Y : Config} {q : ℕ} {k i j m : Fin 22}

theorem contact (hf : Census.Full Y q) (h : edge q k i = true) : Adj Y k i :=
  DrawingCounts.mem_neighbors.mpr ⟨(Price.different h).symm,hf _ _ h⟩

theorem sin_positive (c : Chart Y k) (g : Gaps Y) (hi : Adj Y k i) (hj : Adj Y k j) :
    0 < vol (Y k) (Y i) (Y j) ↔ 0 < sin (c.φ j-c.φ i) :=
  have a := mul_pos (sides g hi).pos (sides g hj).pos
  have b := abs_pos.mpr c.ne
  by rw [← mul_pos_iff_of_pos_left b,c.sinlaw,mul_pos_iff_of_pos_left a]

theorem distinct (c : Chart Y k) (g : Gaps Y) (hi : Adj Y k i) (hj : Adj Y k j)
    (ne : i ≠ j) : c.φ i ≠ c.φ j :=
  fun e =>
    have he : cos 0 * (rad ⟪Y k,Y i⟫*rad ⟪Y k,Y j⟫) =
        ⟪Y i,Y j⟫ - ⟪Y k,Y i⟫ * ⟪Y k,Y j⟫ := by
      rw [c.coslaw i j,prodAt,e,sub_self,add_sub_cancel_left,mul_comm]
    have hh := gap_small (sides g hi) (sides g hj) (g.cap _ _ ne).le he le_rfl
    by linarith only [hh, β_lt]

def incr (x y : ℝ) : ℝ := y-x + if y < x then 2*π else 0

theorem inc_pos {x y : ℝ} (he : x < y+2*π) : 0 ≤ incr x y :=
  if h : y < x then by rw [incr,if_pos h]; linarith only [he]
  else by rw [incr,if_neg h,add_zero]; exact sub_nonneg.mpr (le_of_not_gt h)

theorem inc_lt {x y : ℝ} (he : y < x+2*π) (hs : 0 < sin (y-x)) :
    incr x y < π :=
  have hi : incr x y < 2*π := by unfold incr; split <;> linarith
  have hp : 0 < sin (incr x y) := by unfold incr; split <;> simp [hs]
  lt_of_not_ge fun h =>
    have hn := sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hi.le)
      (show -π ≤ incr x y - 2*π by linarith only [h])
    hp.not_ge (by simpa only [sin_sub_two_pi] using hn)

theorem no_wrap (s : Seed Y) (c : Chart Y k) (g : Gaps Y)
    (hi : Adj Y k i) (hj : Adj Y k j) (hij : Adj Y i j)
    (hm : Adj Y k m) (hl : ∀ u, Adj Y k u → c.φ m ≤ c.φ u)
    (hv : 0 < vol (Y k) (Y i) (Y j)) :
    c.φ j < c.φ i ↔ j = m :=
  ⟨fun h => Classical.byContradiction fun hjm =>
    have hmj := (hl j hj).lt_of_ne (distinct c g hm hj (Ne.symm hjm))
    have hit := inc_lt (c.width j i) ((sin_positive c g hi hj).mp hv)
    have e : c.φ j-c.φ i + 2*π < π := by simpa [incr,h] using hit
    have a : 0 < sin (c.φ m - c.φ i) :=
      (sin_pos_of_pos_of_lt_pi
        (show 0 < c.φ m - c.φ i + 2*π by linarith only [c.width i m])
        (by linarith only [hmj,e])).trans_eq (sin_add_two_pi _)
    have b := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hmj)
      (show c.φ j-c.φ m < π by linarith only [c.width i m,e])
    s.gap_excludes hi hj hij hm (fun f => by rw [f] at h; exact h.not_ge hmj.le)
      hjm (s.orient_of_real hv) (s.orient_of_real ((sin_positive c g hi hm).mpr a))
      (s.orient_of_real ((sin_positive c g hm hj).mpr b)),
   fun hjm => (hjm.symm ▸ hl i hi : c.φ j ≤ c.φ i).lt_of_ne
     (distinct c g hj hi (adj_ne hij).symm)⟩

theorem arc (s : Seed Y) (c : Chart Y k) (g : Gaps Y)
    (hi : Adj Y k i) (hj : Adj Y k j) (hij : Adj Y i j)
    (hm : Adj Y k m) (hl : ∀ u, Adj Y k u → c.φ m ≤ c.φ u)
    (hv : 0 < vol (Y k) (Y i) (Y j)) :
    Strong.corner Y i j k = c.φ j - c.φ i + if j = m then 2*π else 0 :=
  have hit := inc_lt (c.width j i) ((sin_positive c g hi hj).mp hv)
  have hp := mul_pos (sides g hi).pos (sides g hj).pos
  have hc : (⟪Y i,Y j⟫ - ⟪Y k,Y i⟫ * ⟪Y k,Y j⟫) /
      (rad ⟪Y k,Y i⟫ * rad ⟪Y k,Y j⟫) = cos (incr (c.φ i) (c.φ j)) := by
    rw [c.coslaw i j,prodAt,add_sub_cancel_left,mul_div_cancel_left₀ _ hp.ne',incr]
    split <;> simp
  have h₀ := inc_pos (c.width i j)
  have h₁ := arccos_cos h₀ hit.le
  have he := no_wrap s c g hi hj hij hm hl hv
  by
    rw [Strong.corner,Strong.angle,real_inner_comm (Y k) (Y i),real_inner_comm (Y k) (Y j)]
    unfold rad at hc
    rw [hc,h₁,incr,if_congr he rfl rfl]

end
end T22.Strong.Polar
