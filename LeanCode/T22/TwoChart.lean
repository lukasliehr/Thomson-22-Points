import T22.TwoCost
import T22.ForcePlainFit
import T22.TwoFee

/-! Seven charts suffice after exchanging the two anchors. The top chart
is clipped at 0.475 for the side that is not a common contact. -/
noncomputable section
namespace T22.Two
open ForceBern ForcePlain

def mid : Span := ⟨435,515⟩
def lobe : Span := ⟨475,795⟩
def left (c : Bool) (i : Index) : Span :=
  if c then lobe else if i = 2 then ⟨435,475⟩ else span i
def right (c : Bool) (j : Index) : Span :=
  if c then lobe else span j
def indicator (c : Bool) : ℕ := if c then 1 else 0

def Chart (k : Kind) (c : Bool) (i j : Index) :=
  ∀ t a b : ℝ, mid.contains t → (left c i).contains a → (right c j).contains b →
    0 ≤ det t a b → 0 ≤ extra k i j t a b (indicator c) - shared k t a b

def Validated (c : Bool) (i j : Index) :=
  Chart .upper c i j ∧ Chart (if c then .plus else .minus) c i j

structure Collection : Prop where
  c22 : Validated true 2 2
  a00 : Validated false 0 0
  a01 : Validated false 0 1
  a02 : Validated false 0 2
  a11 : Validated false 1 1
  a12 : Validated false 1 2
  a22 : Validated false 2 2

theorem Collection.ordered (h : Collection) (i j : Index) (e : i ≤ j) : Validated false i j := by
  fin_cases i <;> fin_cases j
  · exact h.a00
  · exact h.a01
  · exact h.a02
  · exact False.elim ((by decide : ¬ (1:Index) ≤ 0) e)
  · exact h.a11
  · exact h.a12
  · exact False.elim ((by decide : ¬ (2:Index) ≤ 0) e)
  · exact False.elim ((by decide : ¬ (2:Index) ≤ 1) e)
  · exact h.a22

theorem mid_ok {t : ℝ} (ht : t ∈ full) : mid.contains t := by
  norm_num [mid,Span.contains]
  constructor <;> linarith only [ht.1,ht.2]

theorem er_ok : ErrorBounds := fun w hw => ForcePlain.fit w hw
theorem ff_ok : Fees := fun w hw t ht => fee_lower w hw t ht

theorem Validated.ok {i j : Index} {c : Bool} (h : Validated c i j)
    {t a b v : ℝ} (ht : t ∈ full) (ha : Allowed i a) (hb : Allowed j b)
    (hl : (left c i).contains a) (hr : (right c j).contains b)
    (hv : v^2 = det t a b) (hz : c = true → 0 ≤ v) :
    0 ≤ target t a b v (indicator c) := by
  have hd := (sq_nonneg v).trans_eq hv
  refine le_trans (tests_ok hv hz ?_) (target_le er_ok ff_ok ht ha hb hv _)
  have u := h.1 t a b (mid_ok ht) hl hr hd
  have r := h.2 t a b (mid_ok ht) hl hr hd
  rw [subtract] at u r
  exact ⟨u,by cases c <;> exact r⟩

theorem clipped {a : ℝ} {i : Index} (ha : Allowed i a) (h : a ≤ 0.475) :
    (left false i).contains a := by
  by_cases e : i = 2
  · subst i
    norm_num [Allowed,show span 2 = ⟨435,795⟩ by rfl,Span.contains] at ha
    norm_num [left,Span.contains]
    exact ⟨ha.1,by linarith only [h]⟩
  · simpa only [Allowed,left,Bool.false_eq_true,if_false,if_neg e] using ha

theorem not_top {b : ℝ} {j i : Index} (hb : Allowed j b) (e : j < i) : b ≤ 0.475 := by
  have hj : j ≠ 2 := by
    intro hj
    have h : j.val < i.val := e
    rw [hj] at h
    have hu : i.val < 3 := i.isLt
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hu)) h
  fin_cases j
  · norm_num [Allowed,span,Span.contains] at hb
    linarith only [hb.2]
  · norm_num [Allowed,span,Span.contains] at hb
    linarith only [hb.2]
  · exact False.elim (hj rfl)

theorem shared_box {a : ℝ} (ha : a ∈ interval) (h : 0.475 ≤ a) :
    Allowed 2 a ∧ lobe.contains a := by
  norm_num [Allowed,show span 2 = ⟨435,795⟩ by rfl,lobe,Span.contains]
  constructor <;> constructor <;> linarith only [h,ha.2]

theorem Collection.window (h : Collection) : Window := by
  intro t ht a ha b hb v hv
  constructor
  · intro he
    obtain ⟨i,hi⟩ := covers a ha
    obtain ⟨j,hj⟩ := covers b hb
    rcases le_or_gt i j with e|e
    · simpa only [indicator,Bool.false_eq_true,if_false,Nat.cast_zero] using (h.ordered i j e).ok ht hi hj (clipped hi he) hj hv (by simp)
    · rw [← exchange_side]
      simpa only [indicator,Bool.false_eq_true,if_false,Nat.cast_zero] using (h.ordered j i e.le).ok ht hj hi (clipped hj (not_top hj e)) hi
        (hv.trans (by unfold det; ring)) (by simp)
  · intro h1 h2 h3
    obtain ⟨l,u⟩ := shared_box ha h1
    obtain ⟨r,s⟩ := shared_box hb h2
    simpa only [indicator,if_true,Nat.cast_one] using h.c22.ok ht l r u s hv (fun _ => h3)

#print axioms Collection.window
end T22.Two
