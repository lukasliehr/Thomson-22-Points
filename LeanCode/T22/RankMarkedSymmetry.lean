import T22.RankMarkedBatch
import T22.RefValidate

/-! Reuse within one marked case. The list of active roots can vary
by graph. Equal directed feature rows or two certified zero roots
suffice to transport the ternary polynomial exactly. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Factory MvPolynomial Finset
open CAP.ThreePoint Unordered
set_option maxHeartbeats 2400000

variable (g : Marked) {i j k a b c : Label}

def side (i j : Label) := CAP.slot (16*36) (g.rowIndex.getD i.val 0) j.val

theorem side_at (i j : Label) {k d : ℕ} (hk : k < 6) (hd : d < 6) :
    CAP.slot 16 (g.side i j) (k*6+d) = g.index i j k d :=
  by simpa only [side,index,Nat.add_assoc] using!
    CAP.slot_row 16 36 (g.rowIndex.getD i.val 0) j.val (k*6+d) (by omega)

theorem read_eq {k d : ℕ} (h : g.side i j = g.side a b) (hk : k < 6) (hd : d < 6) :
    g.y i j k d = g.y a b k d := by
  rw [y,y,← g.side_at i j hk hd,← g.side_at a b hk hd,h]

theorem same_segment {w : ℕ} (h : tag w i j = tag w a b) :
    segment w i j = segment w a b :=
  congrArg (fun n =>
      let u := (Moment.Interval.entry n).box
      (⟨u.lo,u.hi,u.nonempty⟩ : Span)) h

theorem same_norm (ij : i ≠ j) (ab : a ≠ b) (h : tag g.word i j = tag g.word a b) :
    norm g.word i j = norm g.word a b := by
  rw [norm,norm,if_neg ij,if_neg ab,same_segment h]

theorem reverse_tag {w : ℕ} (h : tag w i j = tag w a b) :
    tag w j i = tag w b a := by
  simpa only [tag,min_comm i.val j.val,max_comm i.val j.val,min_comm a.val b.val,
    max_comm a.val b.val] using h

theorem feat_eq (ho : g.orders ≤ 6) (hd : g.degree ≤ 5)
    (ij : i ≠ j) (ab : a ≠ b) (h : tag g.word i j = tag g.word a b)
    (r : g.side i j = g.side a b) (x : Fin g.orders) (d : Fin 106) :
    g.feat i j x d = g.feat a b x d := by
  simp only [feat,count,if_neg ij,if_neg ab,g.same_norm ij ab h]
  exact sum_congr rfl fun u hu => by
    have := mem_range.mp hu
    rw [g.read_eq r (x.isLt.trans_le ho) (by omega)]

def compatible (i j k a b c : Label) :=
  (g.nilRoot i j k = true ∧ g.nilRoot a b c = true) ∨
  (g.side i j = g.side a b ∧ g.side i k = g.side a c)
instance (i j k a b c : Label) : Decidable (g.compatible i j k a b c) := by
  unfold compatible
  infer_instance

theorem poly_nil (empty : g.empty = true) (h : g.nilRoot i j k = true) (u v w : Poly) :
    g.forms.rootPoly i j k u v w = 0 := by
  simp only [Data.rootPoly,forms,root]
  apply sum_eq_zero
  intro p _
  rcases Bool.or_eq_true_iff.mp (g.nilRoot_ok h) with a|a
  · simp [feat_zero empty a p,plug]
  · simp [feat_zero empty a p,plug]

theorem poly_copy (empty : g.empty = true) (ho : g.orders ≤ 6) (hd : g.degree ≤ 5)
    (ij : i ≠ j) (ik : i ≠ k) (ab : a ≠ b) (ac : a ≠ c)
    (h : tag g.word i j = tag g.word a b) (l : tag g.word i k = tag g.word a c)
    (r : g.compatible i j k a b c) (u v w : Poly) :
    g.forms.rootPoly i j k u v w = g.forms.rootPoly a b c u v w := by
  rcases r with ⟨e,f⟩|⟨e,f⟩
  · rw [g.poly_nil empty e,g.poly_nil empty f]
  · simp only [Data.rootPoly,forms,root,g.feat_eq ho hd ij ab h e,g.feat_eq ho hd ik ac l f]
    rfl

def shareKey (i j k : Label) := lookup g.shareIndex (min i j) (max i j) k.val

theorem shared (ij : i ≠ j) (ab : a ≠ b) (h : tag g.word i j = tag g.word a b)
    (r : g.shareKey i j k = g.shareKey a b c) :
    g.share i j k = g.share a b c := by
  have e : g.shareWord i j k = g.shareWord a b c := congrArg (pick g.shareWords) r
  simp only [share,g.same_norm ij ab h,e]

def Pattern (i j k a b c : Label) :=
  tag g.word i j = tag g.word a b ∧ tag g.word i k = tag g.word a c ∧
  tag g.word j k = tag g.word b c ∧
  g.shareKey i j k = g.shareKey a b c ∧
  g.shareKey i k j = g.shareKey a c b ∧
  g.shareKey j k i = g.shareKey b c a ∧
  g.compatible i j k a b c ∧ g.compatible j i k b a c ∧ g.compatible k i j c a b

instance (i j k a b c : Label) : Decidable (g.Pattern i j k a b c) := by
  unfold Pattern
  infer_instance

theorem match_eq (empty : g.empty = true) (ho : g.orders ≤ 6) (hd : g.degree ≤ 5)
    (e : Distinct3 i j k) (f : Distinct3 a b c) (hm : g.Pattern i j k a b c)
    (u v w : Poly) :
    g.forms.triplePoly i j k u v w = g.forms.triplePoly a b c u v w := by
  obtain ⟨h₁,h₂,h₃,x,y,z,α,β,γ⟩ := hm
  rw [Data.triplePoly,Data.triplePoly,
    g.poly_copy empty ho hd e.1 e.2.1 f.1 f.2.1 h₁ h₂ α,
    g.poly_copy empty ho hd e.1.symm e.2.2 f.1.symm f.2.2 (reverse_tag h₁) h₃ β,
    g.poly_copy empty ho hd e.2.1.symm e.2.2.symm f.2.1.symm f.2.2.symm
      (reverse_tag h₂) (reverse_tag h₃) γ]
  simp only [forms,g.shared e.1 f.1 h₁ x,g.shared e.2.1 f.2.1 h₂ y,g.shared e.2.2 f.2.2 h₃ z]

end T22.Labelled.Seal.Marked
