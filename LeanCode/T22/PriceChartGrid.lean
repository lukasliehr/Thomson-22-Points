import T22.PriceChartTensor

/-! Convert a cut at a contact-grid boundary to the grid used by its
current face. The endpoints between two live children are shared.
A closed rim ending at 0.515 uses its first interval on the boundary. -/
noncomputable section
namespace T22.Price.Chart.Grid
open Fit (count coord)
set_option maxHeartbeats 1400000

def begin (weak rim : Bool) (a : ℕ) :=
  if weak then 0 else if rim then (a-1)*12/7 else a

def stop (weak rim : Bool) (b : ℕ) :=
  if weak then 6 else if rim then max 1 (((min b 8-1)*12+6)/7) else min b 8

def clip (t : ℝ) (a b : ℕ) :=
  (a = 0 ∨ (475 + 40*(a:ℝ))/1000 ≤ t) ∧ (b = 128 ∨ t ≤ (475 + 40*(b:ℝ))/1000)

def normalized (w r : Bool) (x : ℝ) := (x-Fit.lo w r)/Fit.width w r*Fit.count w r

theorem cover {x : ℝ} {w r : Bool} {a b : ℕ} (ab : a < b)
    (h₀ : (a:ℝ) ≤ normalized w r x) (h₁ : normalized w r x ≤ (b:ℝ)) :
    ∃ i, a ≤ i ∧ i < b ∧ ∃ u ∈ Set.Icc (0:ℝ) 1, x = Fit.coord w r i u :=
  have hn : 0 < (Fit.count w r:ℝ) := by cases w <;> cases r <;> norm_num [Fit.count]
  have hw : 0 < Fit.width w r := by cases w <;> cases r <;> norm_num [Fit.width,Fit.hi,Fit.lo]
  let v := normalized w r x
  have hv : 0 ≤ v := (Nat.cast_nonneg _).trans h₀
  have cut : ∃ i : ℕ, a ≤ i ∧ i < b ∧ (i:ℝ) ≤ v ∧ v ≤ i+1 :=
    (lt_or_eq_of_le h₁).elim
      (fun h => ⟨⌊v⌋₊,Nat.le_floor h₀, Nat.floor_lt hv |>.mpr h,Nat.floor_le hv,(Nat.lt_floor_add_one v).le⟩)
      (fun h => ⟨b-1,by omega,by omega,by rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]; linarith only [h],
        by rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]; linarith only [h]⟩)
  let ⟨i,l,u,hx,hy⟩ := cut
  ⟨i,l,u,v-i,⟨sub_nonneg.mpr hx,by linarith only [hy]⟩,by
    rw [Fit.coord,add_sub_cancel]
    unfold v normalized
    field_simp
    ring⟩

variable {t : ℝ} {a b : ℕ} {w r : Bool}

theorem ends (w r : Bool) (ha : a < 8) (hb : a < b) :
    begin w r a < stop w r b ∧ stop w r b ≤ count w r :=
  by cases w <;> cases r <;> simp only [begin,stop,count,Bool.false_eq_true,if_true,if_false] <;> omega

theorem left (h : t ∈ box w r) (e : clip t a b) :
    (begin w r a:ℝ) ≤ normalized w r t := by
  have ha := e.1
  cases w <;> cases r <;>
    norm_num [box,begin,normalized,Fit.width,Fit.lo,Fit.hi,count] at h ⊢
  · rcases ha with f|f
    · rw [f]; norm_num; linarith only [h.1]
    · linarith only [f]
  · rcases ha with f|f
    · rw [f]; norm_num; linarith only [h.1]
    · have hp : (7:ℝ)*(((a-1)*12/7:ℕ):ℝ) + 12 ≤ 12*a ∨ a = 0 :=
        if g : a = 0 then .inr g else .inl (by exact_mod_cast (show 7*((a-1)*12/7)+12 ≤ 12*a by omega))
      rcases hp with g|g
      · linarith only [f,g]
      · rw [g]; norm_num; linarith only [h.1]
  all_goals linarith only [h.1]

theorem right (h : t ∈ box w r) (e : clip t a b) :
    normalized w r t ≤ (stop w r b:ℝ) := by
  have hb := e.2
  have bu : t ≤ (475 + 40*((min b 8:ℕ):ℝ))/1000 :=
    if g : b < 8 then by
      rw [min_eq_left g.le]; exact hb.resolve_left (by omega)
    else by
      rw [min_eq_right (le_of_not_gt g)]; cases w <;> cases r <;>
        norm_num [box] at h ⊢ <;> linarith only [h.2]
  cases w <;> cases r <;>
    simp only [stop,normalized,Fit.lo,Fit.width,Fit.hi,count,Bool.false_eq_true,if_true,if_false]
  · norm_num only [Nat.cast_ofNat]; linarith only [bu]
  · have hp : (12:ℝ)*(min b 8:ℕ) ≤ 7*((max 1 (((min b 8-1)*12+6)/7):ℕ):ℝ)+12 :=
      by exact_mod_cast (show 12*min b 8 ≤ 7*max 1 (((min b 8-1)*12+6)/7)+12 by omega)
    norm_num only [Nat.cast_ofNat]
    linarith only [bu,hp]
  all_goals norm_num [box] at h ⊢; linarith only [h.2]

theorem selected (ha : a < 8) (hb : a < b) (h : t ∈ box w r) (e : clip t a b) :
    ∃ i, begin w r a ≤ i ∧ i < stop w r b ∧
      ∃ u ∈ Set.Icc (0:ℝ) 1, t = coord w r i u :=
  cover (ends w r ha hb).1 (left h e) (right h e)

end T22.Price.Chart.Grid
