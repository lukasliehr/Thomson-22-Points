import T22.PriceChartSigns
import T22.ParamAffineWidths

/-! Compute all 156 scalar rows of an edge by one weighted sum of
twelve packed integers. A uniform absolute-mass bound permits reading
any requested coefficient with a single shift and mask. -/
noncomputable section
namespace T22.Price.Chart.Batch
open Finset CAP CAP.Enum
open Tri (Vec Index Input)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 65000

def mass (v : Vec) : ℤ := Lanes.add fun j => |v j|
def dot (v f : Vec) := Lanes.add fun j => v j*f j
def packedZ (n : ℕ) (bias : ℤ) (c : Index → ℕ) (v : Vec) :=
  dot v (fun j => (c j:ℤ) - repeatZ n bias)

theorem dot_eq (v f : Vec) : dot v f = ∑ j, v j*f j := Lanes.add_spec _

theorem congr_dot (v : Vec) {a b : Index → ℕ} {bias : ℤ} {n : ℕ}
    (h : ∀ j, a j = b j) : packedZ n bias a v = packedZ n bias b v := by rw [funext h]

theorem exact_dot {n : ℕ} {bias : ℤ} {c : Index → ℕ} (v : Vec)
    (h : ∀ j, c j < 2^(64*n)) :
    packedZ n bias c v = seq n (fun i => dot v (fun j => (slot 64 (c j) i:ℤ)-bias)) := by
  simp only [packedZ,dot_eq,seq_sum,seq_mul,seq_sub,seq_const,seq_decode (h _)]

theorem dot_le {M W : ℤ} {v f : Vec} (hv : mass v ≤ W) (hm : 0 ≤ M)
    (h : ∀ j, |f j| ≤ M) : |dot v f| ≤ W*M :=
  calc
    _ ≤ ∑ j, |v j*f j| := by rw [dot_eq]; exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |v j| * M := sum_le_sum fun j _ =>
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))
    _ = mass v * M := by rw [←sum_mul,mass,Lanes.add_spec]
    _ ≤ _ := mul_le_mul_of_nonneg_right hv hm

def edgeFits (v : Vec) := mass v ≤ 2^32
def words (v : Vec) :=
  shifted 156 (packedZ 156 (2^28) (fun k => Edge.word k) v)

def take (x : ℕ) (j : ℕ) := (slot 64 x j:ℤ)-2^62
def scalar (v : Vec) (i : ℕ) :=
  dot v (fun j => (slot 64 (Edge.word j) i:ℤ)-2^28)

theorem coefficients : ∀ k : Index,
    Edge.word k < 2^(64*156) ∧ ∀ j : Fin 156, slot 64 (Edge.word k) j < 2^29 :=
  by decide +kernel

theorem scalar_le {v : Vec} (hv : edgeFits v) (i : ℕ) (hi : i < 156) :
    |scalar v i| ≤ 2^60 :=
  dot_le hv (show (0:ℤ) ≤ 2^28 from by decide) (fun j => by
    have h : slot 64 (Edge.word j) i < 2^29 := (coefficients j).2 ⟨i,hi⟩
    change |(slot 64 (Edge.word j) i:ℤ)-2^28| ≤ 2^28
    rw [abs_le]; omega)

theorem read {v : Vec} (hv : edgeFits v) (i : ℕ) (hi : i < 156) :
    take (words v) i = scalar v i :=
  have hc : tight 156 (scalar v) :=
    fun j hj => (scalar_le hv _ hj).trans_lt (by decide)
  have he : packedZ 156 (2^28) (fun k => Edge.word k) v = seq 156 (scalar v) :=
    exact_dot v (fun j => (coefficients j).1)
  have hh (j : ℕ) (hj : j < 156) : (scalar v j + 2^62).toNat < 2^64 :=
    (hc.small _ hj).trans (by decide)
  by
    rw [take,words,he,hc.shift,slot_packSum _ _ _ hh i hi]
    exact sub_eq_iff_eq_add.mpr (Int.toNat_of_nonneg (hc.low i hi))

end T22.Price.Chart.Batch
