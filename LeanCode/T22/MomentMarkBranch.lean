import T22.MomentMarkPlace

/-! The insertion threshold changes only the localizing factors,
leaving the polynomial basis on the common full band. -/
noncomputable section
namespace T22.Moment.MarkCharge
open T22.Six QuadCharge
open scoped RealInnerProductSpace

variable {x : Vector6} {a : ℕ} {r : Frame} {Y : Config} {q w : ℕ} {u : ℝ}

theorem loose (h : Cube x) (j : Fin 6) : UnitAt x (Entry.variableAt params j) :=
  ⟨_,Value.var j,h j⟩

theorem contact_at (v : Value x (axis a 0) u)
    (b : u ∈ Set.Icc (0.475:ℝ) 0.795) : UnitAt x (localAxis a .contact 0) := by
  rw [localAxis,if_pos rfl]
  refine ⟨_,((Value.rat _ _ (by decide)).times v).minus (Value.rat _ _ (by decide)),?_⟩
  norm_num
  exact abs_le.mpr ⟨by linarith only [b.1],by linarith only [b.2]⟩

theorem weak_at (v : Value x (axis a 0) u)
    (b : u ∈ Set.Icc (0.334978:ℝ) 0.475) : UnitAt x (localAxis a .weak 0) := by
  rw [localAxis,if_pos rfl]
  refine ⟨_,((Value.rat _ _ (by decide)).times v).minus (Value.rat _ _ (by decide)),?_⟩
  norm_num
  exact abs_le.mpr ⟨by linarith only [b.1],by linarith only [b.2]⟩

theorem rim_at {j : Fin 6} (h₁ : j ≠ 0) (h₂ : j ≠ 5) (v : Value x (axis a j) u)
    (b : u ∈ Set.Icc (0.515:ℝ) 0.795) : UnitAt x (localAxis a .weak j) := by
  rw [localAxis,if_neg h₁,if_neg h₂]
  refine ⟨_,((Value.rat _ _ (by decide)).times v).minus (Value.rat _ _ (by decide)),?_⟩
  norm_num
  exact abs_le.mpr ⟨by linarith only [b.1],by linarith only [b.2]⟩

theorem Geom.full (h : Geom w q a Y r) :
    Edges (vector w Y r) (points r Y) a .full :=
  ⟨h.cube,h.rep,h.side,loose h.cube,by simp,by simp,by simp⟩

theorem Geom.contact (h : Geom w q a Y r) (e : 0.475 ≤ ⟪Y r.i,Y r.j⟫) :
    Edges (vector w Y r) (points r Y) a .contact := by
  refine ⟨h.cube,h.rep,h.side,?_,by simp,by simp,by simp⟩
  intro j
  by_cases eq : j = 0
  · have ij := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.first).1).1
    subst j
    exact contact_at (u:=⟪Y r.i,Y r.j⟫) (h.rep 0 1)
      ⟨e,h.setup.s.cap _ _ (Price.different ij)⟩
  · rw [localAxis,if_neg eq]
    exact loose h.cube j

theorem two_value : Value x (Entry.integer 2) 2 :=
  ⟨_,Models.two,by simp⟩

theorem Geom.weak (h : Geom w q a Y r) (e : ⟪Y r.i,Y r.j⟫ < 0.475) :
    Edges (vector w Y r) (points r Y) a .weak := by
  have hf := h.setup.f
  have hs := h.setup.s
  have hg := h.setup.c.gaps
  have ac := Rim.side hs hg h.first e
  have ad := Rim.side hs hg h.second e
  refine ⟨h.cube,h.rep,h.side,?_,?_,?_,?_⟩
  · intro j
    fin_cases j
    · exact weak_at (h.rep 0 1) ac.ab
    · exact rim_at (by decide) (by decide) (h.rep 0 2) ac.ac
    · exact rim_at (by decide) (by decide) (h.rep 0 3) ad.ac
    · exact rim_at (by decide) (by decide) (h.rep 1 2) ac.bc
    · exact rim_at (by decide) (by decide) (h.rep 1 3) ad.bc
    · exact loose h.cube 5
  · exact fun _ i => Rim.row_sign hs hg hf h.first h.second h.ne e i
  · intro _
    have hr := (Rim.paired hs hg hf h.first h.second h.ne e).rim
    have v := ((Value.rat 513 256 (by decide)).plus
      (two_value.times (h.rep 0 1))).minus
        ((((h.rep 0 2).plus (h.rep 1 2)).plus (h.rep 0 3)).plus (h.rep 1 3))
    exact v.nn (sub_nonneg.mpr (by norm_num; exact hr))
  · intro _
    have hr := Rim.opposite hs hg hf h.first h.second h.ne e
    have v := ((Value.rat 9 32 (by decide)).plus
      ((Value.rat 15 32 (by decide)).times (h.rep 0 1))).minus (h.rep 2 3)
    exact v.nn (sub_nonneg.mpr (by norm_num; exact hr))

end T22.Moment.MarkCharge
