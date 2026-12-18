import T22.PregraphWeakCount

/-! A positive residual on a face with a weak edge is credited
exactly once, independently of the order of its three labels. -/
noncomputable section
namespace T22.Pregraph.Data
open Rank.TripleSum ForceLocal Rank.Labels Strong

def Levy (D : Data) (r : ℕ) := ∀ u v t, u ∈ Price.Chart.box true false → u < 0.475 →
  v ∈ Price.Chart.box false true → t ∈ Price.Chart.box false true →
  0 ≤ 1+2*u*v*t-u^2-v^2-t^2 → scale r ≤ D.comp ⟨true,u⟩ ⟨true,v⟩ ⟨true,t⟩

variable {D : Data} {Y : Frame} {i j k : I} {r : ℕ}

theorem Levy.inserted (h : D.Levy r) (Y : Frame)
    (a : flag Y i j) (b : flag Y i k) (c : flag Y j k) (u : gram Y i j < 0.475) :
    Pregraph.total r (tag Y i j) (tag Y i k) (tag Y j k) ≤ D.comp (tag Y i j) (tag Y i k) (tag Y j k) :=
  have t := Y.eligible
  have z := Y.certified
  have x := (t.encode i j).mp a
  have y := (t.encode i k).mp b
  have w := (t.encode j k).mp c
  have hy := Drawing.Filter.Wheel.sharp t z y x (t.sphere.rev w) u
  have u' : gram Y j i < 0.475 := (real_inner_comm _ _).trans_lt u
  have hw := Drawing.Filter.Wheel.sharp t z w (t.sphere.rev x) (t.sphere.rev y) u'
  have good := h (gram Y i j) (gram Y i k) (gram Y j k) ⟨Y.state.edgeLo _ _ a,u.le⟩ u
    ⟨hy.le,Y.state.cap _ _ (Price.different b)⟩ ⟨hw.le,Y.state.cap _ _ (Price.different c)⟩
    (ForceBern.gram_det Y.state.minimal.1 i j k)
  have vn : ¬ gram Y i k < 0.475 := (le_trans (by norm_num : (0.475:ℝ) ≤ 0.515) hy.le).not_gt
  have wn : ¬ gram Y j k < 0.475 := (le_trans (by norm_num : (0.475:ℝ) ≤ 0.515) hw.le).not_gt
  by simpa [tag,a,b,c,Pregraph.total,toll,u,vn,wn] using good


theorem Levy.on_mesh (h : D.Levy r) (hc : D.Checked) (Y : Frame) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Pregraph.total r (tag Y i j) (tag Y i k) (tag Y j k) ≤ D.comp (tag Y i j) (tag Y i k) (tag Y j k) :=
  if e : (flag Y i j && flag Y i k && flag Y j k) = true then
    let ⟨⟨a,b⟩,c⟩ := (show (flag Y i j = true ∧ flag Y i k = true) ∧ flag Y j k = true from
      by simpa only [Bool.and_eq_true] using e)
    if u : gram Y i j < 0.475 then h.inserted Y a b c u
    else if v : gram Y i k < 0.475 then
      have hm := h.inserted Y b a ((flag_swap Y k j).trans c) v
      by rw [total12,D.comp12]; simpa only [tag_swap Y k j] using hm
    else if w : gram Y j k < 0.475 then
      have hm := h.inserted Y c ((flag_swap Y j i).trans a) ((flag_swap Y k i).trans b) w
      by rw [total23,D.comp23,total12,D.comp12]; simpa only [tag_swap Y k i,tag_swap Y j i] using hm
    else
      have hz : Pregraph.total r (tag Y i j) (tag Y i k) (tag Y j k) = 0 :=
        by simp [Pregraph.total,toll,tag,a,b,c,u,v,w]
      hz.trans_le (hc.on_mesh Y ij ik jk)
  else
    have hz : Pregraph.total r (tag Y i j) (tag Y i k) (tag Y j k) = 0 :=
      by simp only [Pregraph.total,toll,tag,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm] at e ⊢; simp only [if_neg e,add_zero]
    hz.trans_le (hc.on_mesh Y ij ik jk)

end T22.Pregraph.Data
