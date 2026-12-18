import T22.MomentCells
import T22.MomentWeight

/-! One angular star for every vertex. The same angle support at one
triangle can be used at different vertices and for the Delaunay test.
The order of the two incident variables is explicit. -/
noncomputable section
namespace T22.Moment.Marked
open Endgame Census Strong DrawingCounts Rank.Labels
open scoped RealInnerProductSpace Classical

def lower (p rev : Bool) (x y z : ℝ) :=
  if x < 0.475 then
    if rev then Theta.opposite p x z y else Theta.opposite p x y z
  else if y < 0.475 then Theta.incident p y x z
  else if z < 0.475 then Theta.incident p z x y
  else Solid.entryPrice p rev x y z

def signed (p : Bool) (f : Vertex → Vertex → Bool)
    (q : ℕ) (k : Vertex) (Y : Config) :=
  2*Theta.cap p - (∑ i, ∑ j, if face q i j k then
    lower p (f i j) ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ else 0)/2

def Supports := (∀ p, Theta.Interior p) ∧ (∀ p, Theta.Boundary p)

variable {Y : Config} {q w : ℕ} {i j k : Vertex} {x y z : ℝ}

theorem turn_swap (x y z : ℝ) : angle x z y = angle x y z :=
  by simp only [angle,mul_comm]

theorem weak_lower (h : Supports) (p : Bool) (rev : Bool) (b : Rim.Data x y z) :
    (if rev then Theta.opposite p x z y else Theta.opposite p x y z) ≤
       Theta.sign p * angle x y z :=
  if a : rev then by rw [if_pos a,← turn_swap]; exact (h.2 p _ _ _ b.ab b.bc b.ac).1
  else by rw [if_neg a]; exact (h.2 p _ _ _ b.ab b.ac b.bc).1

theorem reverse_face (q : ℕ) (i j k : Vertex) : face q i j k = face q i k j :=
  (Polar.face_flip q i j k).symm

theorem lower_valid (s : Setup Y q w) (h : Supports) (p rev : Bool)
    (e : face q i j k = true) :
    lower p rev ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ ≤
      Theta.sign p * angle ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ :=
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
    from by simpa only [face,Bool.and_eq_true] using e
  if x : ⟪Y i,Y j⟫ < 0.475 then
    by rw [lower,if_pos x]; exact weak_lower h p rev (Rim.side s.s s.c.gaps e x)
  else if y : ⟪Y i,Y k⟫ < 0.475 then
    have b := Rim.side s.s s.c.gaps ((reverse_face _ _ _ _).symm.trans e) y
    have a : ⟪Y j,Y k⟫ ∈ Set.Icc (0.515:ℝ) 0.795 := (real_inner_comm (Y j) (Y k)) ▸ b.bc
    by rw [lower,if_neg x,if_pos y];exact (h.2 p _ _ _ b.ab b.ac a).2
  else if z : ⟪Y j,Y k⟫ < 0.475 then
    have b := Rim.side s.s s.c.gaps ((cyclic_face _ _ _ _).symm.trans e) z
    have a₁ : ⟪Y i,Y j⟫ ∈ Set.Icc (0.515:ℝ) 0.795 := (real_inner_comm (Y i) (Y j)) ▸ b.ac
    have a₂ : ⟪Y i,Y k⟫ ∈ Set.Icc (0.515:ℝ) 0.795 := (real_inner_comm (Y i) (Y k)) ▸ b.bc
    by rw [lower,if_neg x,if_neg y,if_pos z,← turn_swap]; exact (h.2 p _ _ _ b.ab a₁ a₂).2
  else
    by rw [lower,if_neg x,if_neg y,if_neg z];exact
      Solid.entryPrice_le p (h.1 p) rev _ _ _
        ⟨le_of_not_gt x,s.s.cap _ _ (Price.different ij)⟩
        ⟨le_of_not_gt y,s.s.cap _ _ (Price.different ik)⟩
        ⟨le_of_not_gt z,s.s.cap _ _ (Price.different jk)⟩

theorem signed_nonneg (s : Setup Y q w) (hp : Supports)
    (p : Bool) (f : Vertex → Vertex → Bool) (k : Vertex) :
    0 ≤ signed p f q k Y :=
  have lb (i j : Vertex) :
      (if face q i j k then lower p (f i j) ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ else 0) ≤
        Theta.sign p * (if face q i j k then corner Y i j k else 0) :=
    if e : face q i j k then by rw [if_pos e,if_pos e]; exact lower_valid s hp p _ e
    else by rw [if_neg e,if_neg e,mul_zero]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => lb i j
  by
    simp only [← Finset.mul_sum] at hs
    rw [Price.Fan.angle_sum s.s s.f k] at hs
    exact sub_nonneg.mpr (by linarith only [hs,Theta.cap_le p])

def diagonal (q : ℕ) (i j : Vertex) (rev : Vertex → Bool) (Y : Config) :=
  let x := ⟪Y i,Y j⟫
  if x < 0.475 then
    ∑ k, if face q i j k then (
      let y := ⟪Y i,Y k⟫;
      let z := ⟪Y j,Y k⟫;
      -(Theta.incident false x z y + Theta.incident false x y z +
        (if rev k then Theta.opposite true x z y else Theta.opposite true x y z)))
    else 0
  else 0

theorem diagonal_nonneg (s : Setup Y q w) (h : Supports)
    (ij : edge q i j = true) (rev : Vertex → Bool) :
    0 ≤ diagonal q i j rev Y :=
  if weak : ⟪Y i,Y j⟫ < 0.475 then
    have lb : 0 ≤ ∑ k, if face q i j k then Price.Chart.excess (Y i) (Y j) (Y k) else 0 :=
      Price.Chart.delaunay s.s s.f ij weak
    by
      simp only [diagonal,weak,if_true]
      refine lb.trans (Finset.sum_le_sum fun k _ => ?_)
      exact if e : face q i j k then
        have b := Rim.side s.s s.c.gaps e weak
        have x := weak_lower h true (rev k) b
        have y := (h.2 false _ _ _ b.ab b.ac b.bc).2
        have z := (h.2 false _ _ _ b.ab b.bc b.ac).2
        by simp only [e,if_true,Price.Chart.excess,Price.Chart.turn,Theta.sign,
             Bool.false_eq_true,if_false] at x y z ⊢; linarith only [x,y,z]
      else by simp [e]
  else by simp [diagonal,weak]

end T22.Moment.Marked
