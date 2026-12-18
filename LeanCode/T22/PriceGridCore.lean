import T22.PriceGridReuse

/-! The grouped conditional test consumes a sorted triangle once.
Only the corner opposite an optional weak edge changes its role. -/
noncomputable section
namespace T22.Price.Chart.Forest.Group
open CAP CAP.Enum Batch Strong Rank.Labels
open Tri (Weight Vec)
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def pick (q : ℕ) (L : Limits) (d : Detail) (i j k : Vertex) :=
  Nat.beq (Speed.degree q j) 4 || Nat.beq (Speed.degree q k) 4 ||
    mode q L d i j k true

variable {q : ℕ} {L : Limits} {d : Detail} {i j k : Vertex}

theorem grouped_eq (q : ℕ) (L : Limits) (d : Detail) (lt : i < j) (gt : j < k) :
    group q L d i j k =
      (mode q L d i j k false && pick q L d i j k &&
        pick q L d j i k && pick q L d k i j) := by
  let b := d.weight q i j k false
  have ik := lt.trans gt
  have h₀ := attempt_eq q L d i j k false b.a b.b b.c rfl rfl rfl
  have h₁ : attempt q L d i j k true (Rapid.scalarN b.a) (Rapid.scalarN b.b) (Rapid.scalarN b.c) =
      mode q L d i j k true := by
    apply attempt_eq <;> simp only [b,Detail.weight,Part.merge,Detail.part,lt,gt,ik.asymm,if_true,if_false,
      Detail.directedPart,Part.reverse]
  have h₂ : attempt q L d j i k true (Rapid.scalarN b.b) (Rapid.scalarN b.a) (Rapid.scalarN b.c) =
      mode q L d j i k true := by
    apply attempt_eq <;> simp only [b,Detail.weight,Part.merge,Detail.part,lt,gt,ik,lt.asymm,gt.asymm,ik.asymm,
      if_true,if_false,Detail.directedPart,Part.reverse]
  have h₃ : attempt q L d k i j true (Rapid.scalarN b.c) (Rapid.scalarN b.a) (Rapid.scalarN b.b) =
      mode q L d k i j true := by
    apply attempt_eq <;> simp only [b,Detail.weight,Part.merge,Detail.part,lt,gt,ik.asymm,if_true,if_false,
      Detail.directedPart,Part.reverse]
  have force {α : Type} (x : ℕ) (f : ℕ → α) : frcN x f = f x := rfl
  simp only [group,force,pick]
  exact Focus.chain h₀ h₁ h₂ h₃

theorem range_ok (e : allPairs (grouped q L d) = true) (he : edge q i j = true) :
    rangeOK L i j = true := by
  have h := allPairs_sound e i j
  rw [grouped,if_pos he] at h
  exact (Bool.and_eq_true_iff.mp h).1

theorem ordered (e : allPairs (grouped q L d) = true) (lt : i < j) (gt : j < k)
    (h : face q i j k = true) :
    ((mode q L d i j k false = true ∧ pick q L d i j k = true) ∧
      pick q L d j i k = true) ∧ pick q L d k i j = true := by
  have v := allPairs_sound e i j
  have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  rw [grouped,if_pos a] at v
  have ha := ((Bool.or_eq_true _ _).mp (Bool.and_eq_true_iff.mp v).2).resolve_left
    (fun e => Bool.false_ne_true (((Bool.not_eq_true' _).mp e).symm.trans (Nat.blt_eq.mpr lt)))
  have hv := allV_sound ha k
  simpa only [Nat.blt_eq.mpr (show j.val < k.val from gt),h,Bool.not_true,Bool.false_or,
    grouped_eq _ _ _ lt gt,Bool.and_eq_true] using hv

theorem allv {f : Vertex → Bool} (h : ∀ i, f i = true) : allV f = true :=
  (allBelow_iff _ _).mpr fun n _ => h (vertex n)

theorem pair_ok (e : allPairs (grouped q L d) = true) (j k : Vertex) :
    pair q L d j k = true := by
  simp only [pair]
  split
  next edgeOK =>
    refine Bool.and_eq_true_iff.mpr ⟨range_ok e edgeOK, ?_⟩
    apply (Bool.or_eq_true _ _).mpr
    by_cases jk : j < k
    · refine Or.inr (allv ?_)
      intro i
      by_cases hf : face q i j k = true
      · apply (Bool.or_eq_true _ _).mpr
        right
        have ik := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1
        rcases lt_or_gt_of_ne (different ik.1) with a|a
        · have u := (ordered e a jk hf).1.1
          exact Bool.and_eq_true_iff.mpr ⟨(Bool.or_eq_true _ _).mpr (.inr u.1),u.2⟩
        · have r : Nat.blt i.val j.val = false :=
            Bool.eq_false_iff.mpr fun t => a.asymm (Nat.blt_eq.mp t)
          refine Bool.and_eq_true_iff.mpr ⟨(Bool.or_eq_true _ _).mpr (.inl ((Bool.not_eq_true' _).mpr r)),?_⟩
          rcases lt_or_gt_of_ne (different ik.2) with b|b
          · exact (ordered e a b (reverse_face hf)).1.2
          · exact (ordered e jk b ((cyclic_face _ _ _ _).symm.trans hf)).2
      · exact (Bool.or_eq_true _ _).mpr (.inl ((Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr hf)))
    · exact .inl ((Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr (fun x => jk (Nat.blt_eq.mp x))))
  rfl

def Passed (q : ℕ) (L : Limits) (d : Detail) (a b : ℕ) :=
  ∀ j, a ≤ j → j < b → allV (grouped q L d (vertex j)) = true

variable {a b c : ℕ}

theorem prove (e : test q L d a b = true) : Passed q L d a b :=
  fun j h t => have g := (allBelow_iff _ _).mp e (j-a) (by omega)
               by rw [Nat.add_sub_of_le h] at g; exact g

theorem join (l : Passed q L d a b) (r : Passed q L d b c) : Passed q L d a c :=
  fun j lo hi => if e : j < b then l j lo e else r j (le_of_not_gt e) hi

theorem complete (e : Passed q L d 0 22) : Done q L d 0 22 :=
  have hh : allPairs (grouped q L d) = true :=
    (allBelow_iff _ _).mpr fun n hn => e n (Nat.zero_le _) hn
  have he : quickPair q L d = pair q L d := by
    funext i j
    simp only [quickPair,pair,quickMode,mode,quickPrice,price,Tile.amount_eq]
  fun j _ _ => he.symm ▸ allv (pair_ok hh (vertex j))

end T22.Price.Chart.Forest.Group
#print axioms T22.Price.Chart.Forest.Group.complete
