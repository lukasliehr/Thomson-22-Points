import T22.PregraphTotals
import T22.ForceValAnalytic

/-! Reflection of actual mesh labels in the symmetric three-side check. -/
noncomputable section
namespace T22.Pregraph.Data
open Rank.TripleSum ForceLocal Rank.Labels Strong

theorem angle_swap (x y w : ℝ) : angle x y w = angle x w y := by
  simp only [angle,mul_comm y w,mul_comm (Real.sqrt (1-y^2)) (Real.sqrt (1-w^2))]

theorem phase_swap (D : Data) (x y w : Side) : D.phase x y w = D.phase x w y := by
  simp only [phase,Price.Chart.turn,angle_swap x.t y.t w.t,add_comm (angle w.t x.t y.t),mul_right_comm (bit x) (bit y) (bit w)]

theorem comp12 (D : Data) (x y w : Side) : D.comp x y w = D.comp y x w := by
  simp only [comp,D.swap12 x y w,D.phase_swap w x y,add_comm (D.phase x y w) (D.phase y x w)]

theorem comp23 (D : Data) (x y w : Side) : D.comp x y w = D.comp x w y := by
  simp only [comp,D.swap23 x y w,D.phase_swap x y w,add_right_comm (D.phase x w y) (D.phase y x w)]

variable {D : Data} {Y : Frame} {i j k : I}

theorem Checked.opened (h : D.Checked) (x y w : Side)
    (n : (x.e && y.e && w.e) = false) : D.Compare x y w ∧
    D.phase x y w + D.phase y x w + D.phase w x y = 0 := by
  rcases x, y, w with ⟨⟨_|_,x⟩,⟨_|_,y⟩,⟨_|_,w⟩⟩ <;> simp [phase,bit] at n ⊢ <;>
    first | exact h.p0 _ _ _ | exact h.p1 _ _ _ | exact D.compare23 (h.p1 _ _ _)
          | exact D.compare12 (D.compare23 (h.p2 _ _ _))
          | exact D.compare12 (D.compare23 (h.p1 _ _ _))
          | exact D.compare23 (h.p2 _ _ _) | exact h.p2 _ _ _


theorem Checked.inserted (h : D.Checked) (Y : Frame)
    (a : flag Y i j) (b : flag Y i k) (c : flag Y j k) (u : gram Y i j < 0.475) :
    0 ≤ D.comp (tag Y i j) (tag Y i k) (tag Y j k) :=
  have t := Y.eligible
  have z := Y.certified
  have x := (t.encode i j).mp a
  have y := (t.encode i k).mp b
  have w := (t.encode j k).mp c
  have hy := Drawing.Filter.Wheel.sharp t z y x (t.sphere.rev w) u
  have u' : gram Y j i < 0.475 := (real_inner_comm _ _).trans_lt u
  have hw := Drawing.Filter.Wheel.sharp t z w (t.sphere.rev x) (t.sphere.rev y) u'
  have good := h.rim (gram Y i j) (gram Y i k) (gram Y j k) ⟨Y.state.edgeLo _ _ a,u.le⟩ u
    ⟨hy.le,Y.state.cap _ _ (Price.different b)⟩ ⟨hw.le,Y.state.cap _ _ (Price.different c)⟩
    (ForceBern.gram_det Y.state.minimal.1 i j k)
  by simpa only [tag,a,b,c] using good


theorem Checked.on_triangle (h : D.Checked) (Y : Frame)
    (a : flag Y i j) (b : flag Y i k) (c : flag Y j k) :
    0 ≤ D.comp (tag Y i j) (tag Y i k) (tag Y j k) :=
  if u : gram Y i j < 0.475 then h.inserted Y a b c u
  else if v : gram Y i k < 0.475 then
    have hm := h.inserted Y b a ((flag_swap Y k j).trans c) v
    (D.comp12 _ _ _).symm ▸ (by simpa only [tag_swap Y k j] using hm :
      0 ≤ D.comp (tag Y i k) (tag Y i j) (tag Y j k))
  else if w : gram Y j k < 0.475 then
    have hm := h.inserted Y c ((flag_swap Y j i).trans a) ((flag_swap Y k i).trans b) w
    have eq := (D.comp23 (tag Y i j) (tag Y i k) (tag Y j k)).trans
      (D.comp12 (tag Y i j) (tag Y j k) (tag Y i k))
    eq.symm ▸ (by simpa only [tag_swap Y j i,tag_swap Y k i] using hm :
      0 ≤ D.comp (tag Y j k) (tag Y i j) (tag Y i k))
  else
    have hm := h.strong (gram Y i j) (gram Y i k) (gram Y j k)
      ⟨le_of_not_gt u,Y.state.cap _ _ (Price.different a)⟩
      ⟨le_of_not_gt v,Y.state.cap _ _ (Price.different b)⟩
      ⟨le_of_not_gt w,Y.state.cap _ _ (Price.different c)⟩
      (ForceBern.gram_det Y.state.minimal.1 i j k)
    by simpa only [tag,a,b,c] using hm

theorem Checked.on_mesh (h : D.Checked) (Y : Frame) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    0 ≤ D.comp (tag Y i j) (tag Y i k) (tag Y j k) :=
  if e : (flag Y i j && flag Y i k && flag Y j k) = true then
    let ⟨⟨a,b⟩,c⟩ := (show (flag Y i j = true ∧ flag Y i k = true) ∧ flag Y j k = true from
      by simpa only [Bool.and_eq_true] using e)
    h.on_triangle Y a b c
  else
    have ha := Y.state.minimal.1
    let ⟨hc,z⟩ := h.opened (tag Y i j) (tag Y i k) (tag Y j k) (Bool.eq_false_iff.mpr e)
    have lim : Cap Y := Y.state.cap
    have hp := hc (tag_allowed ha lim ij) (tag_allowed ha lim ik) (tag_allowed ha lim jk)
      (ForceBern.gram_det ha i j k)
    by simpa only [comp,z,add_zero] using hp

end T22.Pregraph.Data
