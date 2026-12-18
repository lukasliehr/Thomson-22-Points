import T22.ForceHoleBound
import T22.ForceHoleRoots
import T22.RankForce
import T22.ForceCap

/-! Directed force corrections with an ordinary or an uncharged
test vector. The pole never contributes to the force itself. -/
noncomputable section
open scoped RealInnerProductSpace
namespace T22.ForceHole
open Finset Force CAP.ThreePoint
open Rank (pairs pairs_add pairs_sub pairs_scale)
open Rank.TripleSum (triples triples_add rootPair rootMixed rootConst root_identity split_pair)
open ForceCross (evalCheb scaled)

def poleDot (Y : Config) (p : V) (i j : Label) :=
  evalCheb W (vector (dot Y p i)) * ((dot Y p j-dot Y p i*gram Y i j)*‖Y i-Y j‖⁻¹^3)

def ordForce (Y : Config) (i j k : Label) :=
  if i = j then 0 else evalCheb S (vector (gram Y i j)) * forceProj Y i j k

def adjustment (Y : Config) (p : V) (i j : Label) :=
  -(rootPair (ordForce Y) i j) - (poleDot Y p i j + poleDot Y p j i)

theorem poleDot_sum {Y : Config} (hs : Stationary Y) (p : V) (i : Label) :
    ∑ j, poleDot Y p i j = 0 :=
  have h := congrArg (fun w : V => ⟪p,w⟫) (hs i)
  by
    simp only [poleDot, ← mul_sum,dot,gram]
    simp only [inner_sum,real_inner_smul_right,inner_sub_right,inner_zero_right] at h
    simpa only [mul_comm,mul_left_comm,mul_assoc,zero_mul,mul_zero] using
      congrArg (evalCheb W (vector ⟪p,Y i⟫) * ·) h

theorem ordForce_total {Y : Config} (hs : Stationary Y) :
    pairs (rootPair (ordForce Y)) + triples (rootMixed (ordForce Y)) = 0 :=
  have h : sum3 (ordForce Y) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases e : i=j <;> simp [ordForce,e,←mul_sum,proj_sum hs]
  by simpa only [rootConst,show ∀ i, ordForce Y i i i = 0 from fun i => by simp [ordForce],
    sum_const_zero,zero_add] using (root_identity _).trans h

theorem force_adjust {Y : Config} (hs : Stationary Y) (p : V) :
    pairs (adjustment Y p) + triples (fun i j k => -rootMixed (ordForce Y) i j k) = 0 :=
  have h : pairs (fun i j => poleDot Y p i j + poleDot Y p j i) = 0 :=
    (split_pair _).symm.trans (sum_eq_zero fun i _ =>
      (sum_congr rfl fun j _ => by by_cases h : i=j <;> simp [poleDot,h]).trans (poleDot_sum hs p i))
  have he : pairs (adjustment Y p) =
      -pairs (rootPair (ordForce Y)) - pairs (fun i j => poleDot Y p i j + poleDot Y p j i) :=
    by unfold adjustment; rw [pairs_sub]; simp only [pairs,←sum_neg_distrib,neg_ite,neg_zero]
  have hh : triples (fun i j k => -rootMixed (ordForce Y) i j k) =
      -triples (rootMixed (ordForce Y)) := by simp only [triples, ←sum_neg_distrib, neg_ite,neg_zero]
  by linarith only [h, he, hh, ordForce_total hs]

theorem force_on_pair {Y : Config} (ha : admissible Y) {i j : Label} (h : i < j) :
    ‖Y i - Y j‖⁻¹ - rootPair (ordForce Y) i j =
      ‖Y i - Y j‖⁻¹ * price (gram Y i j) :=
  have h₁ := proj_anchor ha h.ne
  have h₂ := proj_anchor ha h.ne'
  by
    simp only [rootPair,ordForce,if_neg h.ne,if_neg h.ne',if_true,proj_self,mul_zero,
      add_zero,price,gram_symm Y j i,norm_sub_rev (Y j) (Y i)] at h₂ ⊢
    linear_combination -(evalCheb S (vector (gram Y i j))/2) * h₁ -
      (evalCheb S (vector (gram Y i j))/2) * h₂

theorem perpendicular {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    |⟪y,z⟫ - ⟪x,y⟫ * ⟪x,z⟫| ≤ 1 :=
  have h := ForceBern.sphere_det hx hy hz
  have hu : ⟪x,y⟫ ^ 2 ≤ 1 := by simpa [hx,hy] using inner_sq_le x y
  le_of_sq_le_sq (by
    rw [sq_abs]
    unfold ForceBern.det at h
    linarith only [h, sq_nonneg ⟪x,y⟫, mul_nonneg (sub_nonneg.mpr hu)
      (sq_nonneg ⟪x,z⟫)]) zero_le_one

def Boxes (Y : Config) := ∀ i j, i ≠ j → rr.contains (gram Y i j)
def Pole (Y : Config) (p : V) := ∀ i, pp.contains (dot Y p i)

theorem boxes_of {Y : Config} (hy : admissible Y) (hc : Cap Y 0.795) : Boxes Y :=
  fun i j hij => by
    norm_num [rr,ForceBern.Span.contains]
    constructor <;> linarith only [gram_neg_one hy i j, hc i j hij]

theorem pole_of {Y : Config} {p : V} (hy : admissible Y) (hp : ‖p‖ = 1)
    (h : ∀ i, ⟪p,Y i⟫ ≤ 0.817) : Pole Y p :=
  fun i =>
    have lo : -1 ≤ ⟪p,Y i⟫ := (abs_le.mp
      ((abs_real_inner_le_norm p (Y i)).trans_eq (by rw [hp,hy.2,mul_one]))).1
    by norm_num [pp,ForceBern.Span.contains,dot]; constructor <;> linarith only [lo,h i]

theorem special_bound {Y : Config} {p : V} (ha : admissible Y) (hp : ‖p‖ = 1)
    (hb : Boxes Y) (ht : Pole Y p) {i j : Label} (h : i ≠ j) :
    poleDot Y p i j ≤ penalty true (dot Y p i) (gram Y i j) (dot Y p j) :=
  protects (f := true) (ht i)
    (by simpa only [dot, gram, real_inner_comm (Y i) p] using
      perpendicular (ha.2 i) hp (ha.2 j)) (error ha h (hb i j h))

theorem ord_bound {Y : Config} (ha : admissible Y) (hb : Boxes Y)
    {i j k : Label} (hij : i ≠ j) (hik : i ≠ k) :
    ordForce Y i j k ≤ penalty false (gram Y i j) (gram Y i k) (gram Y j k) :=
  by
    rw [ordForce, if_neg hij]
    exact protects (f := false) (hb i j hij)
      (perpendicular (ha.2 i) (ha.2 j) (ha.2 k)) (error ha hik (hb i k hik))

end T22.ForceHole
