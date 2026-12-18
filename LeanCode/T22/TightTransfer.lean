import T22.TightCuts
import T22.TightFit
import T22.TightRawCheck

/-! Separate the sector-independent angular comparison from the local
radial approximation. The only use of the inverse interpolation error
is paid explicitly in every oriented term. -/
noncomputable section
namespace T22.TightCnt.Fit
open ForceBern Finset

theorem rates : Rates := fun i t h => fit i t h
theorem qExchange (u v t : ℝ) : ∀ m : ℕ, Rank.Zonal.Q m u v t = Rank.Zonal.Q m v u t
    | 0 => rfl
    | 1 => by simp only [Rank.Zonal.Q,mul_comm]
    | m+2 => by
      rw [Rank.Zonal.Q_step, Rank.Zonal.Q_step, qExchange u v t (m+1), qExchange u v t m,
        mul_comm u v, mul_comm (1-u^2)]

theorem exchange (x y z : Side) :
    tuned.kernel x y z = tuned.kernel y x z :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [qExchange, mul_comm (tuned.amp _ _ x)]

def allFees (i j k : J) (x y z : ℝ) :=
   correction i j x y z + correction j i y x z +
   correction i k x z y + correction k i z x y +
   correction j k y z x + correction k j z y x

def localCost (i j k : J) (x y z : ℝ) :=
  -tuned.c / 2^49 +
    (poly (lower i) (coord i x) + poly (lower j) (coord j y) + poly (lower k) (coord k z))/20 +
    tuned.credit (side i x) (side j y) (side k z) + allFees i j k x y z

def Proven (i j k : J) : Prop := ∀ x y z, In i x → In j y → In k z →
  0 ≤ det x y z → 0 ≤ tuned.slack (side i x) (side j y) (side k z)

variable {i j k : J} {x y z : ℝ}

theorem rotate (h : Proven j k i) : Proven i j k :=
  fun x y z hx hy hz hd => (h y z x hy hz hx (hd.trans_eq (ForceCross.det_rotate _ _ _))).trans_eq
    (tuned.rotate _ _ _).symm

theorem swap (h : Proven j i k) : Proven i j k :=
  fun x y z hx hy hz hd => (h y x z hy hx hz (hd.trans_eq (ForceCross.det_swap _ _ _))).trans_eq
    (tuned.swap12 _ _ _).symm

theorem bridge (he : key i = key j) (hx : In i x) (hy : In j y) (hz : In k z) (hd : 0 ≤ det x y z) :
    localCost i j k x y z - Raw.angular (key i) (key k) x y z ≤
      tuned.slack (side i x) (side j y) (side k z) := by
  have q : Raw.angular (key i) (key k) x y z =
      2*tuned.kernel (side i x) (side j y) (side k z) +
      2*tuned.kernel (side j y) (side k z) (side i x) +
      2*tuned.kernel (side k z) (side i x) (side j y) := by
    unfold side
    rw [← he]
    rfl
  have xa := (rates i _ hx).1
  have ya := (rates j _ hy).1
  have za := (rates k _ hz).1
  have xy := rate_le rates hx hy hd (key k)
  have yx := rate_le rates hy hx (hd.trans_eq (ForceCross.det_swap _ _ _)) (key k)
  have yz := rate_le rates hy hz (hd.trans_eq (ForceCross.det_rotate _ _ _)) (key i)
  have zy := rate_le (z := x) rates hz hy (hd.trans_eq (by unfold det;ring)) (key i)
  have xz := rate_le (z := y) rates hx hz (hd.trans_eq (by unfold det;ring)) (key j)
  have zx := rate_le (z := y) rates hz hx (hd.trans_eq (by unfold det;ring)) (key j)
  rw [q,localCost,allFees,Data.slack,Data.mixed]
  simp only [Data.term,exchange (side j y) (side i x),exchange (side i x) (side k z),
    exchange (side k z) (side j y)]
  unfold side at *
  linarith only [xa,ya,za,xy,yx,yz,zy,xz,zx]

theorem collect (h : ∀ i j k, Proven i j k) : tuned.Checked := by
  intro x y z hx hy hz hd
  obtain ⟨i,ha,ex⟩ := covers hx
  obtain ⟨j,hb,ey⟩ := covers hy
  obtain ⟨k,hc,ez⟩ := covers hz
  simpa only [ex,ey,ez] using h i j k _ _ _ ha hb hc hd

end T22.TightCnt.Fit
