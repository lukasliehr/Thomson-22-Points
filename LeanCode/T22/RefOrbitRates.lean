import T22.RefOrbitRim

noncomputable section
namespace T22.WeakOrbit
open Finset

abbrev Rates := Fin 4 → ℤ
abbrev Terms := Tri × ℤ × ℤ × ℤ

def Local.terms (r : Local) : Terms := (r.point,r.coef 0,r.coef 1,r.coef 2)

def schedule (l : List Local) : List Terms := (l.filter (fun r => face r.point)).map Local.terms

def charges (s : Rates) : List Terms :=
  [(aFace,6*s 2,12*s 0,12*s 3),(bFace,3*s 2,3*s 2,6*s 1),(cFace,2*s 1,2*s 1,2*s 1)]

def rates (s : Rates) : Rates := fun j => s j / 6
def conform (s : Rates) (l : List Local) :=
  decide (∀ j, 0 ≤ rates s j) && decide (schedule l = charges (rates s))

def dot3 (Y : Config) (u : Terms) :=
  wage u.2.1 * flow Y u.1 0 + wage u.2.2.1 * flow Y u.1 1 +
  wage u.2.2.2 * flow Y u.1 2

def rimTotal (l : List Local) (Y : Config) := (l.map fun r => r.rim Y).sum

theorem avg_rim (Y : Config) {l : List Local} (hc : ∀ r ∈ l, r.clean = true) :
    mean Y (rimTotal l) = ((schedule l).map (dot3 Y)).sum := by
  induction l with
  | nil => simp [rimTotal,schedule,mean]
  | cons r l ih =>
    have he : mean Y r.rim = dot3 Y r.terms := by
      change mean Y (fun X => ∑ i : Axis, wage (r.coef i) * slopeAt X r.point i) = _
      simp only [Fin.sum_univ_three,mean_add,mean_mul]
      rfl
    have hx : mean Y (rimTotal (r::l)) = mean Y r.rim + mean Y (rimTotal l) :=
      mean_add Y r.rim (rimTotal l)
    rw [hx,ih (fun a ha => hc a (List.mem_cons_of_mem _ ha)),he]
    cases h : face r.point
    · have z := (Bool.or_eq_true _ _ |>.mp (hc r List.mem_cons_self)).resolve_left (by simp [h])
      have e (i) := (of_decide_eq_true (Bool.and_eq_true_iff.mp z).2 i).2
      simp [schedule,h,dot3,Local.terms,e,wage]
    · simp [schedule,h]

theorem rim_bound {l : List Local} {k : Fin 4} {Y : Config} {s : Rates}
    (h : Live k Y) (hc : ∀ r ∈ l, r.clean = true) (hr : conform s l = true) :
    0 ≤ mean Y (rimTotal l) := by
  obtain ⟨hn,hv⟩ := Bool.and_eq_true_iff.mp hr
  rw [avg_rim Y hc,of_decide_eq_true hv]
  obtain ⟨a,b,c,d⟩ := slopes_positive h
  have nn (i : Fin 4) : (0:ℝ) ≤ rates s i := by exact_mod_cast (of_decide_eq_true hn i)
  have ha := mul_nonneg (nn 0) a
  have hb := mul_nonneg (nn 3) b
  have hc' := mul_nonneg (nn 2) c
  have hd := mul_nonneg (nn 1) d
  simp only [charges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,dot3,wage,
    Int.cast_mul,Int.cast_ofNat]
  linarith only [ha,hb,hc',hd]

end T22.WeakOrbit
