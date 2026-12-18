import T22.MomentHinge

/-! Simultaneous nonnegativity of the localizing polynomials used by
the moment comparison. These are measured on actual events, before
averaging. No division by an event probability is required. -/
noncomputable section
namespace T22.Moment.Marked
open Strong Endgame Rank.Labels Finset
open scoped RealInnerProductSpace Classical

variable {q w : ℕ} {Y : Config} {i j k : Vertex}

def linear (q : ℕ) (i j : Vertex) (p : Bool) (Y : Config) :=
  let n := Price.lost q (Price.actual Y q) i j
  let t := ⟪Y i,Y j⟫
  if 0.475 ≤ t then
    if p then t - (0.475 + 0.040*n)
    else t - (0.404 + 0.111*n)
  else 0

theorem linear_nonneg (s : Setup Y q w) (h : i < j)
    (e : edge q i j = true) (p : Bool) : 0 ≤ linear q i j p Y :=
  let n := Price.lost q (Price.actual Y q) i j
  have count : n + DrawingCounts.common Y i j = 2 :=
    (Price.lost_eq s.s i j).trans (s.s.adj i j h e)
  if hc : 0.475 ≤ ⟪Y i,Y j⟫ then
    have low := Price.contact_lower s.c h hc n count
    have nle : n ≤ 2 := (Nat.le_add_right _ _).trans_eq count
    by
      simp only [linear,hc,if_true,show Price.lost q (Price.actual Y q) i j = n from rfl]
      interval_cases n <;> cases p <;> norm_num at low ⊢ <;> linarith only [low]
  else by simp [linear,hc]

def shifted (i j k : Vertex) (Y : Config) :=
  Rank.Sides.det (0.817^2) ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ / (1-0.817^2)^3

theorem shifted_nonneg (s : Setup Y q w) (a : face q i j k = true) :
    0 ≤ shifted i j k Y :=
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
    from by simpa only [face,Bool.and_eq_true] using a
  let ⟨v,d,hv,hd,hi,hj,hk,_⟩ := s.s.height i j k ij ik jk
  have hu := s.s.minimal.1.2
  div_nonneg (Rank.Sides.shift_det (hu i) (hu j) (hu k) hv hd hi hj hk) (by norm_num)

inductive Rule (q : ℕ)
  | unit
  | endpoint (a : Axis) (p : Bool)
  | square (a : Axis)
  | contact (i j : Vertex) (lt : i < j) (h : edge q i j = true) (p : Bool)
  | tri (i j k : Vertex)
  | plane (i j k : Vertex) (f : face q i j k = true)
  | hinge (h : Hinge q) (p : SideRule)
  | star (i : Vertex) (p : Bool) (flip : Vertex → Vertex → Bool)
  | delaunay (i j : Vertex) (h : edge q i j = true) (flip : Vertex → Bool)
  | guard (event : Config → Bool) (a : Rule q)
  | scale (c : ℝ) (h : 0 ≤ c) (a : Rule q)
  | add (a b : Rule q)
  | mul (a b : Rule q)
  | required
  | atMost
  | retained (v : Vertex)
  | gate (i j : Vertex) (lt : i < j) (p : Bool)

def Rule.eval (w : ℕ) (Y : Config) : Rule q → ℝ
  | .unit => 1
  | .endpoint a p => if a.live Y then
      (if p then 1+(a.coord w).eval Y else 1-(a.coord w).eval Y) else 0
  | .square a => if a.live Y then 1-((a.coord w).eval Y)^2 else 0
  | .contact i j _ _ p => linear q i j p Y
  | .tri i j k => Minor.Δ ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫
  | .plane i j k _ => shifted i j k Y
  | .hinge h p => h.eval p Y
  | .star i p f => signed p f q i Y
  | .delaunay i j _ f => diagonal q i j f Y
  | .guard event a => if event Y then a.eval w Y else 0
  | .scale c _ a => c * a.eval w Y
  | .add a b => a.eval w Y + b.eval w Y
  | .mul a b => a.eval w Y * b.eval w Y
  | .required => ((∑ i, (Price.actual Y q i).card : ℕ):ℝ) / 2 - 1
  | .atMost => 6 - ((∑ i, (Price.actual Y q i).card : ℕ):ℝ) / 2
  | .retained v => (Rank.degree q v:ℝ) - 4 - (Price.actual Y q v).card
  | .gate i j _ p => if p then (Price.keyOf Y q i j).upper - ⟪Y i,Y j⟫
      else ⟪Y i,Y j⟫ - (Price.keyOf Y q i j).lower

theorem endpoint_nonneg (s : Setup Y q w) (a : Axis) (p : Bool) :
    0 ≤ (Rule.endpoint (q := q) a p).eval w Y :=
  if h : a.live Y then
    have he := abs_le.mp (Coordinate.bound _ (a.fits s h))
    by rw [Rule.eval,if_pos h]; cases p <;> simp <;> linarith only [he.1,he.2]
  else by rw [Rule.eval,if_neg h]

theorem square_nonneg (s : Setup Y q w) (a : Axis) :
    0 ≤ (Rule.square (q := q) a).eval w Y :=
  if h : a.live Y then
    have he := pow_le_pow_left₀ (abs_nonneg _) (Coordinate.bound _ (a.fits s h)) 2
    by rw [Rule.eval,if_pos h]; exact sub_nonneg.mpr (by simpa only [sq_abs,one_pow] using he)
  else by rw [Rule.eval,if_neg h]

theorem Rule.nonneg (s : Setup Y q w) (hp : Supports) : ∀ a : Rule q, 0 ≤ a.eval w Y
  | .unit => zero_le_one
  | .endpoint a p => endpoint_nonneg s a p
  | .square a => square_nonneg s a
  | .contact _ _ lt h p => linear_nonneg s lt h p
  | .tri i j k =>
    have hu := s.s.minimal.1.2
    CAP.ThreePoint.gram_nonneg _ _ _ (hu i) (hu j) (hu k)
  | .plane _ _ _ e => shifted_nonneg s e
  | .hinge h t => h.nonneg s t
  | .star i p f => signed_nonneg s hp p f i
  | .delaunay _ _ e rev => diagonal_nonneg s hp e rev
  | .guard event a => by
    rw [eval]
    split <;> first | exact nonneg s hp a | exact le_rfl
  | .scale _ h a => mul_nonneg h (nonneg s hp a)
  | .add a b => add_nonneg (nonneg s hp a) (nonneg s hp b)
  | .mul a b => mul_nonneg (nonneg s hp a) (nonneg s hp b)
  | .required =>
    have h := Nat.cast_le (α := ℝ) |>.mpr s.total_lower
    by rw [eval]; push_cast at h ⊢; linarith only [h]
  | .atMost =>
    have h := Nat.cast_le (α := ℝ) |>.mpr s.total_upper
    by rw [eval]; push_cast at h ⊢; linarith only [h]
  | .retained v =>
    have h := Nat.cast_le (α := ℝ) |>.mpr (s.separate v)
    by rw [eval]; push_cast at h ⊢; linarith only [h]
  | .gate _ _ lt p =>
    have h := Price.key_interval s.s s.c lt
    by rw [eval]; split <;> first | exact sub_nonneg.mpr h.1 | exact sub_nonneg.mpr h.2

end T22.Moment.Marked
