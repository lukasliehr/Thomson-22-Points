import T22.TwoCharge
import T22.ForceOne

/-! Isolate the twenty triples containing the two given labels from the
1,540-term ledger, without changing their order or multiplicities. -/
noncomputable section
namespace T22.Two
open Real Rank Rank.TripleSum Finset ForceBern CAP.ThreePoint
open Force (others others_card others_swap sum_anchors)
open scoped RealInnerProductSpace
variable {w : Witness} {Y : Config} {i j c : I} {n : V}

def Ordinary (w : Witness) := ∀ (x y z : ℝ), x ∈ Set.Icc (-1:ℝ) 0.795 →
  y ∈ Set.Icc (-1:ℝ) 0.795 → z ∈ Set.Icc (-1:ℝ) 0.795 → 0 ≤ det x y z →
  0 ≤ slack w x y z

theorem lohi (ha : admissible Y) (hu : Force.Cap Y 0.795)
    (hij : i ≠ j) : gram Y i j ∈ Set.Icc (-1:ℝ) 0.795 :=
  have hp := Force.inner_sq_le (Y i) (Y j)
  by
    rw [ha.2,ha.2] at hp
    exact ⟨by unfold TripleSum.gram; nlinarith only [hp,sq_nonneg (⟪Y i,Y j⟫+1)],(hu i j hij).le⟩

def sel (i j : I) (s : I → ℝ) : Triple :=
  fun a b k => if a = i ∧ b = j then s k else 0

theorem sel_sum (hij : i < j) (s : I → ℝ) :
    triples (shares (sel i j s)) = ∑ k ∈ others i j, s k := by
  rw [← share_identity,pairs,sum_eq_single i]
  · rw [sum_eq_single j,if_pos hij,shareSum,← sum_filter]
    · refine sum_congr ?_ fun k _ => by simp [sel]
      ext k
      simp [others,and_comm,ne_comm]
    · intro b _ hb
      simp [sel,shareSum,hb]
    · simp
  · intro a _ ha
    simp [sel,shareSum,ha]
  · simp

theorem sym12 (w : Witness) (x y z : ℝ) : slack w y x z = slack w x y z := by
  unfold slack
  ring

theorem sym31 (w : Witness) (x y z : ℝ) : slack w z x y = slack w x y z := by
  unfold slack
  ring

theorem left_over (ha : admissible Y) (hu : Force.Cap Y 0.795)
    (ho : Ordinary w) (hij : i < j) :
    (∑ k ∈ others i j, slack w (gram Y i j) (gram Y i k) (gram Y j k)) ≤
      triples (localSlack w Y) := by
  rw [← sel_sum hij]
  refine triples_mono fun a b k ab bk => ?_
  have ak := ab.trans bk
  simp only [shares,sel,localSlack]
  by_cases e : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := e
    simp [ab.ne',bk.ne']
  by_cases d : a = i ∧ k = j
  · obtain ⟨rfl,rfl⟩ := d
    simp [bk.ne,ab.ne',exchange Y b k]
    exact (sym12 _ _ _ _).le
  by_cases f : b = i ∧ k = j
  · obtain ⟨rfl,rfl⟩ := f
    simp [ab.ne,exchange Y a b,exchange Y a k]
    exact (sym31 _ _ _ _).le
  rw [if_neg e,if_neg d,if_neg f,zero_add,zero_add]
  exact ho _ _ _ (lohi ha hu ab.ne) (lohi ha hu ak.ne) (lohi ha hu bk.ne) (gram_det ha a b k)

theorem negative (ha : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ ceiling)
    (hw : w ∈ witnesses) (ho : Ordinary w) (hij : i < j) (hc : c ∈ others i j)
    (ht : 0 < 1 - gram Y i j ^ 2) {ε : ℝ} (hε : ε^2 = 1) :
    sumMarked Y i j c (oriented (Y i) (Y j) ε) w < 0 := by
  have hb := both ha hw hij.ne ht hε
  have he := left_over ha (Force.cap ha hs hu) ho hij
  have hm := ledger ha hs w
  have hk := adjust_zero w ha hs hij.ne (oriented_left (Y i) (Y j) ε)
    (oriented_right (Y i) (Y j) ε) hc
  dsimp only at hb
  simp only [sumMarked,marked,sum_add_distrib,hk,sum_const,others_card hij.ne,nsmul_eq_mul,
    Nat.cast_ofNat] at hb ⊢
  linarith only [hu,positive_budget hw,hb,he,hm]

end T22.Two
