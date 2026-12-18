import T22.MomentStrong
import T22.MomentMinor
import T22.MomentTheta

/-! All-contact weights on graph 264. The stabilizer acts on the
angles and the signed cofactor at the same time as on the vertices. -/
noncomputable section
namespace T22.Moment.Solid
open Census Endgame FaceDraw Rank.Labels Finset
open scoped RealInnerProductSpace

abbrev g := graph .r264
abbrev ν (Y : Config) (i j : Vertex) := ⟪Y i,Y j⟫

variable {Y : Config} {q : ℕ} {i j k l : Vertex} {σ : Equiv.Perm Vertex}

theorem pull_cross (h : Drawing.NoCross Y 0.470) (p : Equiv.Perm Vertex) :
    Drawing.NoCross (Y ∘ p) 0.470 :=
  fun _ _ _ _ a b c d e f => h _ _ _ _ (p.injective.ne a) (p.injective.ne b)
    (p.injective.ne c) (p.injective.ne d) (p.injective.ne e) (p.injective.ne f)

theorem pull_angles (h : Strong.Angles q Y) (p : Iso q q σ) :
    Strong.Angles q (Y ∘ σ) :=
  fun k =>
    let f := fun i j => if Strong.face q i j (σ k) then Strong.corner Y i j (σ k) else 0
    calc
      _ = ∑ i, ∑ j, f (σ i) (σ j) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
          by simp only [Strong.face,f,p i j,p i k,p j k,Strong.corner,Function.comp_apply]; rfl
      _ = ∑ i, ∑ j, f i j :=
        (sum_congr rfl fun i _ => Equiv.sum_comp σ (f (σ i))).trans
          (Equiv.sum_comp σ (fun i => ∑ j, f i j))
      _ = _ := h (σ k)

structure Setup (Y : Config) : Prop where
  state : State Y g
  full : Full Y g
  gaps : Drawing.Gaps Y
  crossing : Drawing.NoCross Y 0.470
  angles : Strong.Angles g Y
  spans : Covered (T22.Moment.Interval.span word) Y

theorem setup (s : State Y g) (f : Full Y g) (hg : Drawing.Gaps Y)
    (hn : Drawing.NoCross Y 0.470) (ha : Strong.Angles g Y)
    (k : Fin members.samples.n) : Setup (Y ∘ members.samples.order k) :=
  let ⟨iso,h⟩ := members.stable k
  let p := members.samples.order k
  have st := relabel_state s iso
  have gap := T22.Moment.Interval.transported_gaps hg p
  ⟨st,fun i j a => f _ _ ((iso i j).symm.trans a),gap,
    pull_cross hn p,pull_angles ha iso,Interval.certified st gap (h.pull (full_marks f)) domains⟩

def entryPrice (p swap : Bool) (x y z : ℝ) :=
  if swap then Theta.contact p x z y else Theta.contact p x y z

theorem entryPrice_le (p : Bool) (hp : Theta.Interior p) (swap : Bool)
    (x y z : ℝ) (hx : x ∈ Set.Icc (0.475:ℝ) 0.795) (hy : y ∈ Set.Icc (0.475:ℝ) 0.795)
    (hz : z ∈ Set.Icc (0.475:ℝ) 0.795) :
    entryPrice p swap x y z ≤ Theta.sign p * Strong.angle x y z :=
  if h : swap then
    have e : Strong.angle x z y = Strong.angle x y z := by
      simp only [Strong.angle,mul_comm]
    by rw [entryPrice,if_pos h,e.symm]; exact hp x z y hx hz hy
  else by rw [entryPrice,if_neg h]; exact hp x y z hx hy hz

def signedStar (flip : Vertex → Vertex → Bool) (p : Bool) (k : Vertex) (Y : Config) :=
  2*Theta.cap p - (∑ i, ∑ j, if Strong.face g i j k then
    entryPrice p (flip i j) (ν Y i j) (ν Y i k) (ν Y j k) else 0)/2

theorem signedStar_nonneg (s : Setup Y) (flip : Vertex → Vertex → Bool) (p : Bool) (h : Theta.Interior p) (k : Vertex) :
    0 ≤ signedStar flip p k Y :=
  have e (i j : Vertex) (he : edge g i j = true) : ν Y i j ∈ Set.Icc (0.475:ℝ) 0.795 :=
    ⟨s.full i j he,s.state.cap i j (Price.different he)⟩
  have lb (i j : Vertex) :
      (if Strong.face g i j k then entryPrice p (flip i j) (ν Y i j) (ν Y i k) (ν Y j k) else 0) ≤
        Theta.sign p * (if Strong.face g i j k then Strong.corner Y i j k else 0) :=
    if a : Strong.face g i j k then
      let ⟨⟨ij,ik⟩,jk⟩ := show (edge g i j = true ∧ edge g i k = true) ∧ edge g j k = true
        from by simpa only [Strong.face,Bool.and_eq_true] using a
      by rw [if_pos a,if_pos a]; exact entryPrice_le p h _ _ _ _ (e _ _ ij) (e _ _ ik) (e _ _ jk)
    else by rw [if_neg a,if_neg a,mul_zero]
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => lb i j
  by
    simp only [← mul_sum] at hs
    rw [s.angles k] at hs
    exact sub_nonneg.mpr (by linarith only [hs,Theta.cap_le p])

def faceDet (Y : Config) (i j k : Vertex) :=
  Rank.Sides.det (0.817^2) (ν Y i j) (ν Y i k) (ν Y j k) / (1-0.817^2)^3

theorem faceDet_nonneg (s : Setup Y) (a : Strong.face g i j k = true) :
    0 ≤ faceDet Y i j k :=
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge g i j = true ∧ edge g i k = true) ∧ edge g j k = true
    from by simpa only [Strong.face,Bool.and_eq_true] using a
  let ⟨v,d,hv,hd,hi,hj,hk,_⟩ := s.state.height i j k ij ik jk
  have hu := s.state.minimal.1.2
  div_nonneg (Rank.Sides.shift_det (hu i) (hu j) (hu k) hv hd hi hj hk) (by norm_num)

theorem cofactor_nonneg (s : Setup Y) (a : Strong.face g i j k = true)
    (b : Strong.face g i j l = true) (ne : k ≠ l) :
    0 ≤ Minor.cof (Y i) (Y j) (Y k) (Y l) - 0.047 :=
  sub_nonneg.mpr
    ((Minor.cofactor_bound s.state s.gaps a b
      (Strong.Polar.opposite s.state s.full s.crossing j i a b ne)).trans_eq
      (Minor.cof_eq _ _ _ _).symm)

structure Axis where
  i : Vertex
  j : Vertex
  lt : i < j
  power : ℕ

def Axis.coord (a : Axis) : Coordinate :=
  ⟨a.i, a.j, some (Interval.span word a.i a.j), a.power⟩

def Axis.z (a : Axis) (Y : Config) :=
  (Interval.span word a.i a.j).norm (ν Y a.i a.j)

theorem Axis.bound (a : Axis) (s : Setup Y) : |a.z Y| ≤ 1 :=
  Box.norm_le _ (s.spans _ _ a.lt)

theorem Axis.fits (a : Axis) (s : Setup Y) : a.coord.Fits Y := s.spans _ _ a.lt

inductive Weight where
  | unit
  | endpoint (a : Axis) (p : Bool)
  | square (a : Axis)
  | tri (i j k : Vertex)
  | plane (i j k : Vertex) (f : Strong.face g i j k = true)
  | cofactor (i j k l : Vertex) (ne : k ≠ l)
      (a : Strong.face g i j k = true) (b : Strong.face g i j l = true)
  | angle (flip : Vertex → Vertex → Bool) (p : Bool) (k : Vertex)
  | mul (a b : Weight)
  | add (a b : Weight)
  | scale (r : ℝ) (h : 0 ≤ r) (a : Weight)

def Weight.value (Y : Config) : Weight → ℝ
  | .unit => 1
  | .endpoint a p => if p then 1+a.z Y else 1-a.z Y
  | .square a => 1-(a.z Y)^2
  | .tri i j k => Minor.Δ (ν Y i j) (ν Y i k) (ν Y j k)
  | .plane i j k _ => faceDet Y i j k
  | .cofactor i j k l _ _ _ => Minor.cof (Y i) (Y j) (Y k) (Y l) - 0.047
  | .angle f p k => signedStar f p k Y
  | .mul a b => value Y a * value Y b
  | .add a b => value Y a + value Y b
  | .scale r _ a => r * value Y a

theorem Weight.nonneg (s : Setup Y) (hp : ∀ p, Theta.Interior p) :
    ∀ a, 0 ≤ value Y a
  | .unit => zero_le_one
  | .endpoint a p =>
    have t := abs_le.mp (a.bound s)
    if h : p then by rw [value,if_pos h]; linarith only [t.1]
    else by rw [value,if_neg h]; exact sub_nonneg.mpr t.2
  | .square a =>
    have h := pow_le_pow_left₀ (abs_nonneg _) (a.bound s) 2
    sub_nonneg.mpr (by simpa only [sq_abs,one_pow] using h)
  | .tri i j k =>
    have h := s.state.minimal.1.2
    CAP.ThreePoint.gram_nonneg _ _ _ (h i) (h j) (h k)
  | .plane _ _ _ f => faceDet_nonneg s f
  | .cofactor _ _ _ _ ne a b => cofactor_nonneg s a b ne
  | .angle f p k => signedStar_nonneg s f p (hp p) k
  | .mul a b => mul_nonneg (nonneg s hp a) (nonneg s hp b)
  | .add a b => add_nonneg (nonneg s hp a) (nonneg s hp b)
  | .scale _ h a => mul_nonneg h (nonneg s hp a)

end T22.Moment.Solid
