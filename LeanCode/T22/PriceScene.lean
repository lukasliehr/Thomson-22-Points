import T22.PriceChart

/-! The numerical inputs to C15 range over finite markings, degree
and path classes, and scalar intervals. No intervals are sampled. -/
noncomputable section
namespace T22.Price.Chart
open Real Finset FaceDraw Rank.Labels Strong
open Rank (pairs charge Pairs Label)
open Rank.Star (Marking)
open scoped RealInnerProductSpace Classical

def select (q : ℕ) (W : Marking) (i j : Label) : TypeKey :=
  ⟨edge q i j, Rank.common q i j, lost q W i j, decide (j ∈ W i)⟩

def fits (q : ℕ) (W : Marking) (i j : Label) (t : ℝ) : Prop :=
  let e := select q W i j
  t ∈ Set.Icc e.lower e.upper

structure Possible (q : ℕ) (W : Marking) : Prop extends Admissible q W where
  symmetric (i j : Label) : j ∈ W i ↔ i ∈ W j
  simple (i j : Label) : i < j → (select q W i j).allowed q i j
  near : (∑ i, (W i).card) ≤ 2 → (∑ i, Rank.Star.extreme q i (W i)) ≤ 4

variable {Y : Config} {q : ℕ} {p : Plan} {i j k : Label}

theorem possible (s : Census.State Y q) (c : Compatible Y q) (n : ¬ Census.Full Y q) :
    Possible q (actual Y q) :=
  ⟨admissible_stars s c n,fun _ _ => reverse,fun _ _ e => key_allowed s e,
    fun h => (extreme_actual s).trans_le (c.near ((sum_congr rfl fun i _ => actual_size s i).symm.trans_le h))⟩

theorem flip_edge (Y : Config) (q : ℕ) (i j : Label) :
    select q (actual Y q) i j = select q (actual Y q) j i :=
  have h : lostSet q (actual Y q) i j = lostSet q (actual Y q) j i :=
    Finset.ext fun a => mem_lost.trans ((show touches q a (actual Y q a) i j ↔ touches q a (actual Y q a) j i from by
      simp only [touches,or_comm,and_left_comm,and_comm,and_assoc]).trans mem_lost.symm)
  by simp only [select,lost,h,Rank.edge_swap q i j,Rank.common_swap q i j,
    show (j ∈ actual Y q i) = (i ∈ actual Y q j) from propext reverse]

theorem fit_actual (s : Census.State Y q) (c : Compatible Y q) (i j : Label) (e : i ≠ j) :
    fits q (actual Y q) i j ⟪Y i,Y j⟫ :=
  (lt_or_gt_of_ne e).elim (fun l => key_interval s c l)
    (fun l => by
      rw [fits,flip_edge,real_inner_comm]
      exact key_interval s c l)

def localRaw (p : Plan) (q : ℕ) (W : Marking) (i j k : Label) (t u v : ℝ) :=
  if i<j then
    chargeAt p i j t - (Price.directed W p.sheet.prices i j + Price.directed W p.sheet.prices j i) -
    p.sheet.pairLo i j - 2 * due q p.sheet.prices k (W k) i j + p.faceLink i j k t u v +
    sign q i j k * p.transfer i j t (decide (j ∈ W i)) -
    (if j ∈ W i then p.β i j else 0) * turn t u v
  else 0

def localFee (p : Plan) (q : ℕ) (W : Marking) (i j k : Label) (t u v : ℝ) :=
  localRaw p q W i j k t u v + localRaw p q W j i k t v u + p.α k * angle t u v

theorem raw_eq (e : face q i j k = true) (Y : Config) (p : Plan) :
    directed p q Y i j k =
      localRaw p q (actual Y q) i j k ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ :=
  by simp only [directed,raw,e,if_true,localRaw,Plan.term,excess,beforeLoss]


theorem fee_eq (e : face q i j k = true) (Y : Config) (p : Plan) :
    fee p q Y i j k = localFee p q (actual Y q) i j k ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ :=
  have e' : face q j i k = true := by
    simpa only [face,Rank.edge_swap q j i,Bool.and_assoc,Bool.and_comm (edge q j k)] using e
  by simp only [fee,anglePrice,Strong.corner,raw_eq e, raw_eq e',localFee,e,if_true,
    real_inner_comm (Y i) (Y j)]

def TriangleChecks (p : Plan) (q : ℕ) (W : Marking) :=
  ∀ i j k, face q i j k = true → ∀ t u v : ℝ, fits q W i j t → fits q W i k u → fits q W j k v →
    0 ≤ localFee p q W i j k t u v + localFee p q W j k i v t u + localFee p q W k i j u v t

def SingleChecks (p : Plan) (q : ℕ) (W : Marking) :=
  ∀ i j, i < j → edge q i j = false → ∀ t : ℝ, fits q W i j t →
    p.subsidy q i j t ≤ 2 * (chargeAt p i j t - rebate q W p.sheet.prices i j - p.sheet.pairLo i j)

theorem checked_face (s : Census.State Y q) (c : Compatible Y q)
    (h : TriangleChecks p q (actual Y q)) : TriangleLower p q Y :=
  fun i j k e =>
    let ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    let ⟨x,y⟩ := Bool.and_eq_true_iff.mp a
    have r := h i j k e _ _ _ (fit_actual s c _ _ (different x)) (fit_actual s c _ _ (different y))
      (fit_actual s c _ _ (different b))
    have e' := (cyclic_face q i j k).symm.trans e
    have e'' := (cyclic_face q j k i).symm.trans e'
    by simpa only [fee_eq e,fee_eq e',fee_eq e'',real_inner_comm (Y i) (Y j),
      real_inner_comm (Y i) (Y k), real_inner_comm (Y j) (Y k)] using r

end T22.Price.Chart
