import T22.RankWideMixed

/-! The highly symmetric witnesses may use different column orders
at equal roots. Compare the full feature Gram coefficients when an
index match does not suffice. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Factory MvPolynomial Finset
open CAP.ThreePoint Unordered CAP.Enum
set_option maxHeartbeats 3000000

variable (g : Marked) {i j k a b c : Label}

def gramAligned (i j k a b c : Label) : Bool :=
  allBelow (fun l =>
    let d := g.degree+1-l
    allBelow (fun s =>
      allBelow (fun t =>
        let x := g.y i j l s
        let y := g.y i k l t
        let z := g.y a b l s
        let w := g.y a c l t
        Nat.beq (Nat.add (Packed.pos x y) (Packed.neg z w))
                (Nat.add (Packed.pos z w) (Packed.neg x y))) d) d) g.orders

theorem aligned (h : g.gramAligned i j k a b c = true)
    {l s t : ℕ} (hl : l < g.orders) (hs : s < g.degree+1-l) (ht : t < g.degree+1-l) :
    g.gramTerm i j k l s t = g.gramTerm a b c l s t :=
  have hm := Nat.beq_eq.mp ((allBelow_iff _ _).mp ((allBelow_iff _ _).mp
    ((allBelow_iff _ _).mp h l hl) s hs) t ht)
  by
    change Packed.pos (g.y i j l s) (g.y i k l t) + Packed.neg (g.y a b l s) (g.y a c l t) =
      Packed.pos (g.y a b l s) (g.y a c l t) + Packed.neg (g.y i j l s) (g.y i k l t) at hm
    rw [gramTerm,gramTerm,Packed.dot_eq,Packed.dot_eq]
    omega

theorem roots_expanded (ok : validStore g.rows = true) (i j h : Label) (l : ℕ)
    (u v : Poly) :
    (∑ r : Fin 106, plug (g.feat i j l r) u * plug (g.feat i h l r) v) =
      ∑ d ∈ range (g.count i j l), ∑ e ∈ range (g.count i h l),
        C ((g.gramTerm i j h l d e : ℝ)/4^39) *
          plug (norm g.word i j) u ^ d * plug (norm g.word i h) v ^ e :=
  let x := plug (norm g.word i j) u
  let y := plug (norm g.word i h) v
  let A := fun r : Fin 106 => fun d => C ((entry (g.y i j l d) r.val : ℝ)/2^39)*x^d
  let B := fun r : Fin 106 => fun e => C ((entry (g.y i h l e) r.val : ℝ)/2^39)*y^e
  (sum_congr rfl fun r _ => congrArg₂ (· * ·) (g.feature_poly i j l r u)
    (g.feature_poly i h l r v)).trans ((product_sum _ _ A B).trans
      (sum_congr rfl fun d _ => sum_congr rfl fun e _ =>
        g.gram_eq ok i j h l d e (x^d) (y^e)))

def EitherRoot (i j k a b c : Label) :=
  g.compatible i j k a b c ∨ g.gramAligned i j k a b c = true

instance (i j k a b c : Label) : Decidable (g.EitherRoot i j k a b c) := by
  unfold EitherRoot
  infer_instance

theorem gram_copy (rows : validStore g.rows = true) (empty : g.empty = true)
    (ho : g.orders ≤ 6) (hd : g.degree ≤ 5)
    (ij : i ≠ j) (ik : i ≠ k) (ab : a ≠ b) (ac : a ≠ c)
    (h : tag g.word i j = tag g.word a b) (l : tag g.word i k = tag g.word a c)
    (r : g.EitherRoot i j k a b c) (u v w : Poly) :
    g.forms.rootPoly i j k u v w = g.forms.rootPoly a b c u v w := by
  rcases r with r|r
  · exact g.poly_copy empty ho hd ij ik ab ac h l r u v w
  · simp only [Data.rootPoly,forms,root]
    refine sum_congr rfl fun t _ => congrArg (· * circle u v w t.val) ?_
    simp only [Matrix.one_apply,apply_ite C,map_one,map_zero,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
      sum_ite_eq',mem_univ,if_true]
    simp
    refine (g.roots_expanded rows i j k t.val u v).trans
      (Eq.trans ?_ (g.roots_expanded rows a b c t.val u v).symm)
    simp only [count,if_neg ij,if_neg ik,if_neg ab,if_neg ac,
      g.same_norm ij ab h,g.same_norm ik ac l]
    refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
    rw [g.aligned r t.isLt (mem_range.mp hd) (mem_range.mp he)]

def GramPattern (i j k a b c : Label) :=
  tag g.word i j = tag g.word a b ∧ tag g.word i k = tag g.word a c ∧
  tag g.word j k = tag g.word b c ∧
  g.shareKey i j k = g.shareKey a b c ∧
  g.shareKey i k j = g.shareKey a c b ∧
  g.shareKey j k i = g.shareKey b c a ∧
  g.EitherRoot i j k a b c ∧ g.EitherRoot j i k b a c ∧ g.EitherRoot k i j c a b

instance (i j k a b c : Label) : Decidable (g.GramPattern i j k a b c) := by
  unfold GramPattern
  infer_instance

theorem gram_match_eq (rows : validStore g.rows = true) (empty : g.empty = true) (ho : g.orders ≤ 6) (hd : g.degree ≤ 5)
    (e : Distinct3 i j k) (f : Distinct3 a b c) (hm : g.GramPattern i j k a b c)
    (u v w : Poly) :
    g.forms.triplePoly i j k u v w = g.forms.triplePoly a b c u v w := by
  obtain ⟨h₁,h₂,h₃,x,y,z,α,β,γ⟩ := hm
  rw [Data.triplePoly,Data.triplePoly,
    g.gram_copy rows empty ho hd e.1 e.2.1 f.1 f.2.1 h₁ h₂ α,
    g.gram_copy rows empty ho hd e.1.symm e.2.2 f.1.symm f.2.2 (reverse_tag h₁) h₃ β,
    g.gram_copy rows empty ho hd e.2.1.symm e.2.2.symm f.2.1.symm f.2.2.symm
      (reverse_tag h₂) (reverse_tag h₃) γ]
  simp only [forms,g.shared e.1 f.1 h₁ x,g.shared e.2.1 f.2.1 h₂ y,g.shared e.2.2 f.2.2 h₃ z]

end T22.Labelled.Seal.Marked
