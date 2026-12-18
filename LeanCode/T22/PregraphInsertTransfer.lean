import T22.PregraphInsertCuts
import T22.PregraphInsertFit
import T22.PregraphInsertRawCheck

/-! Separate the sector-independent angular comparison from the local
radial approximation. The only use of the inverse interpolation error
is paid explicitly in every oriented term. -/
noncomputable section
namespace T22.Pregraph.Insert.Fit
open ForceBern Finset

theorem rates : Rates := fun i t h => fit i t h
theorem qExchange (u v t : ℝ) : ∀ m : ℕ, Rank.Zonal.Q m u v t = Rank.Zonal.Q m v u t
    | 0 => rfl
    | 1 => by simp only [Rank.Zonal.Q,mul_comm]
    | m+2 => by
      rw [Rank.Zonal.Q_step, Rank.Zonal.Q_step, qExchange u v t (m+1), qExchange u v t m,
        mul_comm u v, mul_comm (1-u^2)]

theorem exchange (x y z : Side) :
    rowInsert.kernel x y z = rowInsert.kernel y x z :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [qExchange, mul_comm (rowInsert.amp _ _ x)]

def allFees (i j k : J) (x y z : ℝ) :=
   correction i j x y z + correction j i y x z +
   correction i k x z y + correction k i z x y +
   correction j k y z x + correction k j z y x

def localCost (i j k : J) (x y z : ℝ) :=
  -rowInsert.c / 2^49 +
    (poly (lower i) (coord i x) + poly (lower j) (coord j y) + poly (lower k) (coord k z))/20 +
    rowInsert.credit (side i x) (side j y) (side k z) + allFees i j k x y z

def Proven (i j k : J) : Prop := ∀ x y z, In i x → In j y → In k z →
  0 ≤ det x y z → 0 ≤ rowInsert.slack (side i x) (side j y) (side k z)

variable {i j k : J} {x y z : ℝ}

theorem rotate (h : Proven j k i) : Proven i j k :=
  fun x y z hx hy hz hd => (h y z x hy hz hx (hd.trans_eq (ForceCross.det_rotate _ _ _))).trans_eq
    (rowInsert.rotate _ _ _).symm

theorem swap (h : Proven j i k) : Proven i j k :=
  fun x y z hx hy hz hd => (h y x z hy hx hz (hd.trans_eq (ForceCross.det_swap _ _ _))).trans_eq
    (rowInsert.swap12 _ _ _).symm

theorem bridge (he : key i = key j) (hx : In i x) (hy : In j y) (hz : In k z) (hd : 0 ≤ det x y z) :
    localCost i j k x y z - Raw.angular (key i) (key k) x y z ≤
      rowInsert.slack (side i x) (side j y) (side k z) := by
  have q : Raw.angular (key i) (key k) x y z =
      2*rowInsert.kernel (side i x) (side j y) (side k z) +
      2*rowInsert.kernel (side j y) (side k z) (side i x) +
      2*rowInsert.kernel (side k z) (side i x) (side j y) := by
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


theorem check0 (p : ∀ i j k, Proven (outside i) (outside j) (outside k)) :
    rowInsert.Full false false := by
  intro u v w hu hv hw hd
  obtain ⟨i,hi⟩ := covers0 hu
  obtain ⟨j,hj⟩ := covers0 hv
  obtain ⟨k,hk⟩ := covers0 hw
  simpa only [s0] using p i j k u v w hi hj hk hd

theorem check1 (p : ∀ i j k, Proven (outside i) (outside j) (inside k)) :
    rowInsert.Full false true := by
  intro u v w hu hv hw hd
  obtain ⟨i,hi⟩ := covers0 hu
  obtain ⟨j,hj⟩ := covers0 hv
  obtain ⟨k,hk⟩ := covers1 hw
  simpa only [s0,s1] using p i j k u v w hi hj hk hd

theorem check2 (p : ∀ i j k, Proven (inside i) (inside j) (outside k)) :
    rowInsert.Full true false := by
  intro u v w hu hv hw hd
  obtain ⟨i,hi⟩ := covers1 hu
  obtain ⟨j,hj⟩ := covers1 hv
  obtain ⟨k,hk⟩ := covers0 hw
  simpa only [s0,s1] using p i j k u v w hi hj hk hd

end T22.Pregraph.Insert.Fit
