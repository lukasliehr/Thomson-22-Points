import T22.RankCorners

/-! Parameterizations of the three product intervals and normalized determinant. -/
noncomputable section
namespace T22.Rank.Sides

inductive Band where
  | far | edge | strong

namespace Band

def mesh : Band → Bool
  | .far => false
  | _ => true

def lo : Band → ℤ
  | .far => -40
  | .edge => 167489
  | .strong => 95

def step : Band → ℕ
  | .far => 59
  | .edge => 230011
  | .strong => 64

def den : Band → ℕ
  | .far => 40
  | .edge => 500000
  | .strong => 200

def contains (b : Band) (t : ℝ) : Prop :=
  (b.lo:ℝ) ≤ t * b.den ∧ t * b.den ≤ (b.lo:ℝ) + b.step

def chart (b : Band) (u : ℝ) : Side :=
  ⟨b.mesh, ((b.lo:ℝ) + b.step*u) / b.den⟩

def nativeCoord (b : Band) (u : ℝ) : ℝ :=
  match b with
  | .strong => (70011 + 160000*u)/230011
  | _ => u

theorem to_chart {b : Band} {t : ℝ} (h : b.contains t) :
    ∃ u : ℝ, (0 ≤ u ∧ u ≤ 1) ∧ b.chart u = ⟨b.mesh,t⟩ :=
  have hd : 0 < (b.den:ℝ) := by cases b <;> norm_num [den]
  have hs : 0 < (b.step:ℝ) := by cases b <;> norm_num [step]
  ⟨(t*b.den-b.lo)/b.step, ⟨div_nonneg (sub_nonneg.mpr h.1) hs.le,
      (div_le_iff₀ hs).mpr (by linarith only [h.2])⟩,
    congrArg (Side.mk b.mesh) ((div_eq_iff hd.ne').mpr
      (by rw [mul_div_cancel₀ _ hs.ne', add_sub_cancel]))⟩

theorem arg_eq (b : Band) (u : ℝ) :
    Scalar.Kind.arg b.mesh.toNat (b.chart u).t = 2*b.nativeCoord u - 1 := by
  cases b <;> norm_num [mesh,chart,lo,step,den,nativeCoord,Scalar.Kind.arg,Scalar.Kind.shift,
    Scalar.Kind.width] <;> ring

def original : Bool → Band
  | false => far
  | true => edge

theorem original_chart (b : Band) (u : ℝ) :
    (original b.mesh).chart (b.nativeCoord u) = b.chart u := by
  cases b <;> norm_num [mesh,chart,lo,step,den,nativeCoord,original] <;> ring

end Band

def det (h x y z : ℝ) :=
  (1-h)^3 + 2*(x-h)*(y-h)*(z-h) - (1-h)*((x-h)^2+(y-h)^2+(z-h)^2)

def Proven (a b c : Band) (h : ℝ) : Prop :=
  ∀ x y z : ℝ, a.contains x → b.contains y → c.contains z → 0 ≤ det h x y z →
    0 ≤ slack ⟨a.mesh,x⟩ ⟨b.mesh,y⟩ ⟨c.mesh,z⟩

theorem Side.bonus_swap (x y z : Side) : x.bonus y z = x.bonus z y := by
  rw [Side.bonus, Side.bonus, Nat.add_comm]

theorem swap12 (x y z : Side) : slack x y z = slack y x z := by
  rw [slack, slack, mixed, mixed, z.bonus_swap x y]
  ring

theorem swap23 (x y z : Side) : slack x y z = slack x z y := by
  rw [slack, slack, mixed, mixed, x.bonus_swap y z]
  ring

variable {a b c : Band} {h : ℝ}

theorem Proven.swap12 (p : Proven a b c h) : Proven b a c h :=
  fun x y z hx hy hz hd =>
    (p y x z hy hx hz (hd.trans_eq (by unfold det; ring))).trans_eq (Sides.swap12 _ _ _)

theorem Proven.swap23 (p : Proven a b c h) : Proven a c b h :=
  fun x y z hx hy hz hd =>
    (p x z y hx hz hy (hd.trans_eq (by unfold det; ring))).trans_eq (Sides.swap23 _ _ _)

structure Checked : Prop where
  zero : Proven .far .far .far 0
  one : Proven .far .far .edge 0
  two : Proven .far .edge .edge 0
  three : Proven .edge .strong .strong (0.817^2)

end T22.Rank.Sides
