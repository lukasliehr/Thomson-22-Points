import T22.RefComm

noncomputable section
namespace T22.Labelled.Unordered
open Factory T22.Labelled.Kronecker

def good (Y : Config) (i j k : Label) : Prop :=
  S.c i j k ≤ tri (S.data.roots Y) (S.data.shares Y) i j k

def pairGood (Y : Config) (i j : Label) : Prop :=
  K (S.data.roots Y) (S.data.shares Y) (S.data.zonal Y) (extras E Y) i j ≤
    ‖Y i - Y j‖⁻¹ + S.ε i j

theorem flip_pair (Y : Config) (i j : Label) (h : pairGood Y i j) : pairGood Y j i :=
  have hd : diagonal (S.data.roots Y) i j = diagonal (S.data.roots Y) j i :=
    by unfold diagonal; ring
  have hs (k : Label) : (if i ≠ k ∧ j ≠ k then S.data.shares Y i j k else 0) =
      (if j ≠ k ∧ i ≠ k then S.data.shares Y j i k else 0) :=
    by simp only [and_comm,share_swap Y i j k]
  have he : extras E Y i j = extras E Y j i :=
    by simp only [E, penalty_eval,Reference.center_comm i j,real_inner_comm (Y i) (Y j)]
  by simpa only [pairGood,K,allocated,hs,hd,zonal_swap S.data Y i j,he,loss_swap i j,
       norm_sub_rev (Y i) (Y j)] using h

theorem flip_first (Y : Config) (i j k : Label) (h : good Y i j k) : good Y j i k :=
  have e : tri (S.data.roots Y) (S.data.shares Y) i j k =
      tri (S.data.roots Y) (S.data.shares Y) j i k :=
    by rw [tri,tri,share_swap Y i j k,root_swap S.data Y k i j]; ring
  (c_swap i j k).1.symm.trans_le (le_trans h e.le)

theorem flip_last (Y : Config) (i j k : Label) (h : good Y i j k) : good Y i k j :=
  have e : tri (S.data.roots Y) (S.data.shares Y) i j k =
      tri (S.data.roots Y) (S.data.shares Y) i k j :=
    by rw [tri,tri,share_swap Y j k i,root_swap S.data Y i j k]; ring
  (c_swap i j k).2.symm.trans_le (le_trans h e.le)

theorem ordered (Y : Config) (h : ∀ i j k, i < j → j < k → good Y i j k)
    (i j k : Label) (hd : CAP.ThreePoint.Distinct3 i j k) : good Y i j k :=
  have step {a b c : Label} (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) : good Y a b c :=
    (lt_or_gt_of_ne hbc).elim (h a b c hab) fun cb =>
      flip_last Y a c b ((lt_or_gt_of_ne hac).elim
        (fun ac => h a c b ac cb)
        (fun ca => flip_first Y c a b (h c a b ca hab)))
  (lt_or_gt_of_ne hd.1).elim
    (fun e => step e hd.2.1 hd.2.2)
    (fun e => flip_first Y j i k (step e hd.2.2 hd.2.1))

def Pairs : Prop := ∀ i j, i < j → pairPass i j = true
def Triples : Prop := ∀ i j k, i < j → j < k → triplePass i j k = true

theorem comparison {s : ℝ} {Y : Config} (hp : Pairs) (ht : Triples)
    (hs : s ∈ Set.Icc s₀ (s₀ + 1 / 10^104)) (ha : admissible Y) (hy : Reference.Domain Y) :
    Local.Comparison (P s) Y :=
  have hi := Reference.in_box ha hy
  have pair {i j : Label} (h : i < j) : pairGood Y i j :=
    S.pair_sound E ha hi h.ne (pair_sound h.ne (hp i j h))
  have tr (i j k : Label) (h : i < j) (e : j < k) : good Y i j k :=
    have distinct : CAP.ThreePoint.Distinct3 i j k := ⟨h.ne,(h.trans e).ne,e.ne⟩
    S.triple_sound ha hi distinct (triple_sound distinct (ht i j k h e))
  have total : 185.287535345521810745 ≤ S.bound :=
    (show (185.287535345521810745 : ℝ) =
      (↑(185287535345521810745 : ℕ) : ℝ) / 10^18 by norm_num).trans_le
      (Ledger.total_sound refVerified checked_rounding)
  have he : S.bound = lower (S.data.roots Y) S.c (S.data.zonal Y) S.ε := by
    simp only [Sheet.bound,lower,trace,S.data.eval_rootCost ha,S.data.eval_labelCost ha]
  have hcmp := total.trans (he.trans_le (compare (Y := Y) (share := S.data.shares Y)
    (extra := extras E Y) (S.data.roots_nonneg ha) (S.data.zonal_nonneg ha) (ordered Y tr)
    (fun i j hn => (lt_or_gt_of_ne hn).elim pair (fun e => flip_pair Y j i (pair e)))))
  ⟨Reference.center,Reference.center_bound hs, by
    simpa only [E,penalty_sum Y Reference.center Reference.center_comm,sub_eq_add_neg] using hcmp⟩

end T22.Labelled.Unordered
