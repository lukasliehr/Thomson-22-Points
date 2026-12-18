import T22.FaceDrawOrder

noncomputable section
open T22.Drawing
namespace T22.FaceDraw.Seed
variable {Y : Config} (s : Seed Y) {i j k l : L}

theorem orient_pos (i j k : L) :
    s.orient i j k = true ↔ 0 < vol (s.Z i) (s.Z j) (s.Z k) := pos_yes

theorem no_three (h : Three Y i j k l)
    (h₁ : s.orient i j k) (h₂ : s.orient i j l) (h₃ : s.orient i l k)
    (h₄ : s.orient l j k) : False := by
  have he := volume_relation (s.Z i) (s.Z l) (s.Z j) (s.Z k)
  rw [vol_cycle (s.Z k), vol_cycle (s.Z j),vol_swap (s.Z i) (s.Z l) (s.Z j)] at he
  exact
    have a := (s.orient_pos _ _ _).mp h₁
    have b := (s.orient_pos _ _ _).mp h₂
    have c := (s.orient_pos _ _ _).mp h₃
    have d := (s.orient_pos _ _ _).mp h₄
    s.three _ _ _ _ h _ _ _ _ d.le c.le b.le a.le (by positivity)
      (by rw [smul_neg,← sub_eq_add_neg,sub_eq_zero,sub_eq_iff_eq_add.mp he]; module)

theorem no_four (h : Two Y i j k l) :
    ¬(s.orient i k l ≠ s.orient j k l ∧
        s.orient i k l = s.orient l i j ∧ s.orient j k l = s.orient k i j) := by
  intro e
  have hr := s.triple i k l h.2.2.1 h.2.2.2.1 (adj_ne h.2.1)
  exact
    let ⟨hij,hkl,hik,hil,hjk,hjl⟩ := h
    have ht := s.triple j k l hjk hjl (adj_ne hkl)
    have hv := volume_relation (s.Z i) (s.Z j) (s.Z k) (s.Z l)
    have hn {a b c : L} (h : ¬s.orient a b c) : vol (s.Z a) (s.Z b) (s.Z c) ≤ 0 :=
      not_lt.mp (fun v => h ((s.orient_pos _ _ _).mpr v))
    if h₁ : s.orient i k l then
      have h₂ : ¬s.orient j k l := fun u => e.1 (h₁.trans u.symm)
      have hs := (s.orient_pos _ _ _).mp h₁
      have hY := (s.orient_pos _ _ _).mp (e.2.1.symm.trans h₁)
      have hX := hn (a := k) (b := i) (c := j) (fun v => h₂ (e.2.2.trans v))
      s.two _ _ _ _ h _ _ _ _ (neg_nonneg.mpr (hn h₂)) hs.le hY.le (neg_nonneg.mpr hX)
        (by linarith [hn h₂]) (by rw [sub_eq_iff_eq_add.mp hv]; module)
    else
      have h₂ : s.orient j k l := by cases q : s.orient j k l <;> grind
      have hs := (s.orient_pos _ _ _).mp h₂
      have hX := (s.orient_pos _ _ _).mp (e.2.2.symm.trans h₂)
      have hY := hn (a := l) (b := i) (c := j) (fun v => h₁ (e.2.1.trans v))
      s.two _ _ _ _ h _ _ _ _ hs.le (neg_nonneg.mpr (hn h₁)) (neg_nonneg.mpr hY) hX.le
        (by linarith [hn h₁]) (by rw [show -vol (s.Z i) (s.Z k) (s.Z l) • s.Z j = _ from neg_smul _ _, sub_eq_iff_eq_add.mp hv]; module)

theorem gap_excludes (hij : Adj Y i j) (hik : Adj Y i k) (hjk : Adj Y j k)
    (hil : Adj Y i l) (hjl : j ≠ l) (hkl : k ≠ l) (h₁ : s.orient i j k)
    (h₂ : s.orient i j l) (h₃ : s.orient i l k) : False := by
  by_cases h₄ : s.orient l j k
  · exact s.no_three ⟨hij,hik,hjk,adj_ne hil,hjl,hkl⟩ h₁ h₂ h₃ h₄
  · exact s.no_four ⟨hil,hjk,adj_ne hij,adj_ne hik,hjl.symm,hkl.symm⟩
      ⟨fun e => h₄ (e.symm.trans h₁), h₁.trans
        (h₃.symm.trans (s.rotate k i l).symm), by
          rw [s.rotate j i l,s.orient_swap (adj_ne hij) (adj_ne hil) hjl,h₂]
          exact Bool.eq_false_iff.mpr h₄⟩

end T22.FaceDraw.Seed
