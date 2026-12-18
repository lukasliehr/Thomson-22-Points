import T22.ForceBernOrderedBox
import T22.ForceCrossCircuit

/-! A permutation of equal endpoint types preserves the comparison.
For XXY only the first two products are sorted. For YYY all three are. -/
noncomputable section
namespace T22.ForceCross
open ForceBern Rank.Zonal Kind Edge Site

theorem qswap (u v t : ℝ) : ∀ n : ℕ, Q n u v t = Q n v u t
  | 0 => rfl
  | 1 => by rw [Q, Q, mul_comm u v]
  | n+2 => by rw [Q_step,Q_step, qswap u v t n, qswap u v t (n+1),mul_comm u v,
      mul_comm (1-u^2) (1-v^2)]

theorem swap_root (a : Site) (p q : Edge) (u v t : ℝ) :
    perRoot a p q u v t = perRoot a q p v u t :=
  have h : kernel a p q u v t = kernel a q p v u t :=
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
      by rw [qswap u v t, mul_comm (amp a p m r u)]
  by rw [perRoot, perRoot, h]; ring

theorem swapXY (u v t : ℝ) : slack XXY u v t = slack XXY v u t := by
  simp only [slack,tags,sites,swap_root A X X u v t,
    swap_root B X Y v t u,swap_root B Y X t u v]
  ring

theorem swapYY (u v t : ℝ) : slack YYY u v t = slack YYY v u t := by
  simp only [slack,tags,sites,swap_root B Y Y u v t,
    swap_root B Y Y v t u,swap_root B Y Y t u v]
  ring

theorem rotateYY (u v t : ℝ) : slack YYY u v t = slack YYY v t u := by
  simp only [slack,tags,sites]
  ring

theorem det_swap (u v t : ℝ) : det u v t = det v u t := by unfold det; ring
theorem det_rotate (u v t : ℝ) : det u v t = det v t u := by unfold det; ring

def Checked (k : Kind) (s : Bool) : Prop :=
  ∀ u v t, inBox (tags k).1 u → inBox (tags k).2.1 v → inBox (tags k).2.2 t →
    posIn (tags k).1 u ≤ posIn (tags k).2.1 v →
    (s = true → posIn (tags k).2.1 v ≤ posIn (tags k).2.2 t) →
    0 ≤ det u v t → 0 ≤ slack k u v t

theorem checked {k : Kind} {s : Bool} {P : CAP.Bernstein.Params} {A B d : ℕ}
    (hd : 0 < d) (h : (Code.triple k).agreesR P A d = true)
    (hs : OrderSign s P A B)
    (hc : ConeOK P B d (span (tags k).1) (span (tags k).2.1) (span (tags k).2.2)) :
    Checked k s :=
  fun _ _ _ hi hj hk h₁ h₂ dh =>
    have hpos := hs.on_box hc hi hj hk h₁ h₂ dh
    have h₀ := (div_nonneg hpos (Nat.cast_nonneg d)).trans_eq (R.agreesR_sound hd h _ _ _).symm
    by simpa only [Code.triple_val,(Span.param (width_pos _) hi).2,
      (Span.param (width_pos _) hj).2,(Span.param (width_pos _) hk).2] using h₀

theorem permutationXXY (h : Checked XXY false) : SlackOK XXY :=
  fun Z ha i j k hi hj hk =>
    have d := ForceBern.gram_det ha i j k
    (le_total (posIn X (Force.gram Z i j)) (posIn X (Force.gram Z i k))).elim
      (fun he => h _ _ _ hi hj hk he (by simp) d)
      (fun he => (h _ _ _ hj hi hk he (by simp)
        (d.trans_eq (det_swap _ _ _))).trans_eq (swapXY _ _ _))

theorem sortedYY (h : Checked YYY true) (u v t : ℝ) (a : inBox Y u) (b : inBox Y v)
    (c : inBox Y t) (d : 0 ≤ det u v t) (uv : posIn Y u ≤ posIn Y v) :
    0 ≤ slack YYY u v t :=
  (le_total (posIn Y v) (posIn Y t)).elim
    (fun vt => h _ _ _ a b c uv (fun _ => vt) d)
    (fun tv => (le_total (posIn Y u) (posIn Y t)).elim
      (fun ut =>
        (h _ _ _ a c b ut (fun _ => tv)
          (d.trans_eq ((det_rotate _ _ _).trans
            ((det_swap _ _ _).trans (det_rotate _ _ _).symm)))).trans_eq
          ((rotateYY u t v).trans ((swapYY t v u).trans (rotateYY u v t).symm)))
      (fun tu =>
        (h _ _ _ c a b tu (fun _ => uv) (d.trans_eq (det_rotate _ _ _).symm)).trans_eq
          (rotateYY _ _ _)))

theorem permutationYYY (h : Checked YYY true) : SlackOK YYY :=
  fun Z ha i j k hi hj hk =>
    have d := ForceBern.gram_det ha i j k
    (le_total (posIn Y (Force.gram Z i j)) (posIn Y (Force.gram Z i k))).elim
      (fun he => sortedYY h _ _ _ hi hj hk d he)
      (fun he => (sortedYY h _ _ _ hj hi hk (d.trans_eq (det_swap _ _ _)) he).trans_eq (swapYY _ _ _))

end T22.ForceCross
