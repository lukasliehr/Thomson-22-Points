import T22.PriceCells

/-! Replace all global markings in the uncut chart test by the four
possible states of a triangle, and one lost-neighbor count on a nonedge.
The two strong rims of an inserted edge both have lower bound 0.515. -/
noncomputable section
namespace T22.Price.Chart
open Finset Rank.Labels Strong
open Rank (Label)
open Rank.Star (Marking)
open scoped Classical

def mark (W : Marking) (i j : Label) := decide (j ∈ W i)

def box (weak rim : Bool) :=
  if weak then Set.Icc (0.334978:ℝ) 0.475
  else if rim then Set.Icc (0.515:ℝ) 0.795 else Set.Icc (0.475:ℝ) 0.795

def eligible (q : ℕ) (i j : Label) (weak : Bool) :=
  weak = true → Rank.degree q i ≠ 4 ∧ Rank.degree q j ≠ 4

structure Pattern (q : ℕ) (i j k : Label) (a b c : Bool) : Prop where
  one : (a && b || a && c || b && c) = false
  first : eligible q i j a
  second : eligible q i k b
  third : eligible q j k c

variable {q : ℕ} {W : Marking} {i j k : Label} {t : ℝ}

theorem marked : mark W i j = true ↔ j ∈ W i := decide_eq_true_iff

theorem mark_rev (hw : Possible q W) (i j : Label) : mark W i j = mark W j i :=
  by simp only [mark,hw.symmetric i j]

theorem Possible.allowed (hw : Possible q W) (ne : i ≠ j) :
    (select q W i j).allowed q i j :=
  if h : i < j then hw.simple _ _ h
  else
    let ⟨ha,hb,hc,hd⟩ := hw.simple j i (lt_of_le_of_ne (le_of_not_gt h) ne.symm)
    have lost_rev : lost q W i j = lost q W j i :=
      have e : lostSet q W i j = lostSet q W j i :=
        Finset.ext fun l => mem_lost.trans ((show touches q l (W l) i j ↔ touches q l (W l) j i from by
          simp only [touches,or_comm,and_left_comm,and_comm,and_assoc]).trans mem_lost.symm)
      congrArg card e
    have eq : select q W i j = select q W j i := by
      simp only [select,Rank.edge_swap q i j,Rank.common_swap q i j,lost_rev,hw.symmetric i j]
    by rw [eq]; exact ⟨ha,hb.trans (Rank.edge_swap q j i),hc.trans (Rank.common_swap q j i),
      fun w => (hd w).symm⟩

theorem Possible.joint (hw : Possible q W) (e : edge q j k = true)
    (h : mark W i j = true) : mark W i k = false :=
  Bool.eq_false_of_not_eq_true fun x => Bool.false_ne_true
    (((hw.localChoice i).2.2.2.2.2.2.2 j (marked.mp h) k (marked.mp x)).symm.trans e)

theorem Possible.pattern (hw : Possible q W) (hf : face q i j k = true) :
    Pattern q i j k (mark W i j) (mark W i k) (mark W j k) :=
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
    from by simpa only [face,Bool.and_eq_true] using hf
  have one : (mark W i j && mark W i k || mark W i j && mark W j k ||
      mark W i k && mark W j k) = false := by
    by_cases first : mark W i j = true
    · simp [first,hw.joint jk first,hw.joint ik ((mark_rev hw i j).symm.trans first)]
    by_cases second : mark W i k = true
    · have x := hw.joint ij ((mark_rev hw i k).symm.trans second)
      simp [first,second,mark_rev hw j k,x]
    simp [first,second]
  ⟨one,(hw.allowed (different ij)).2.2.2,(hw.allowed (different ik)).2.2.2,
    (hw.allowed (different jk)).2.2.2⟩

theorem Possible.rim (hw : Possible q W) (hf : face q i j k = true)
    (h : (mark W i k || mark W j k) = true) : 0 < lost q W i j :=
  let ⟨f,jk⟩ := Bool.and_eq_true_iff.mp hf
  let ⟨_,ik⟩ := Bool.and_eq_true_iff.mp f
  card_pos.mpr ⟨k,mem_lost.mpr ⟨(Rank.edge_swap _ _ _).trans ik,
    (Rank.edge_swap _ _ _).trans jk,((Bool.or_eq_true _ _).mp h).imp
      (fun a => (hw.symmetric _ _).mp (marked.mp a))
      (fun a => (hw.symmetric _ _).mp (marked.mp a))⟩⟩

theorem Possible.cell (hw : Possible q W) (hf : face q i j k = true) (ht : fits q W i j t) :
    t ∈ box (mark W i j) (mark W i k || mark W j k) := by
  have e := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1
  change t ∈ Set.Icc (TypeKey.lower ⟨_,_,_,mark W i j⟩) (TypeKey.upper ⟨_,_,_,mark W i j⟩) at ht
  simp only [TypeKey.lower,TypeKey.upper,e,if_true,Set.mem_Icc] at ht
  by_cases a : mark W i j = true
  · simpa only [box,a,if_true,Set.mem_Icc] using ht
  simp only [if_neg a] at ht
  by_cases b : (mark W i k || mark W j k) = true
  · have x := (hw.rim hf b).ne'
    simp only [box,if_neg a,b,if_true,Set.mem_Icc,if_neg x] at ht ⊢
    split at ht <;> exact ⟨by linarith only [ht.1],ht.2⟩
  simp only [box,if_neg a,if_neg b,Set.mem_Icc]
  split_ifs at ht <;> exact ⟨by linarith only [ht.1],ht.2⟩

end T22.Price.Chart
