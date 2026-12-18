import T22.RefSixMatrix

/-! Lower-triangular four-point factors. A row i has at most 7*(i+1)
active columns. The other columns are identically zero by construction.
Each off-diagonal contraction is calculated only in the lower triangle. -/

noncomputable section
namespace T22.Six.Tri
open Finset MvPolynomial Entry

def half {m : ℕ} (f : Fin m → Fin m → ℝ) (i j : Fin m) : ℝ :=
  if j < i then 2*f i j else if j = i then f i j else 0

theorem half_total {m : ℕ} (f : Fin m → Fin m → ℝ) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, half f i j) = ∑ i, ∑ j, f i j :=
  have e (i j) : half f i j + half f j i = f i j + f j i :=
    (lt_trichotomy j i).elim
      (fun h => by simp only [half,if_pos h,if_neg h.asymm,if_neg h.ne',hs i j,add_zero,two_mul])
      (fun h => h.elim (fun h => by simp [half,h])
        (fun h => by simp only [half,if_pos h,if_neg h.asymm,if_neg h.ne',hs i j,zero_add,two_mul]))
  have eq := sum_congr (s₁ := univ) rfl fun i _ => sum_congr (s₁ := univ) rfl fun j _ => e i j
  have es (u : Fin m → Fin m → ℝ) : (∑ i, ∑ j, u j i) = ∑ i, ∑ j, u i j := sum_comm
  by simp only [sum_add_distrib,es (half f),es f] at eq
     linarith only [eq]

variable {m : ℕ}
def active (i : Fin m) := 7*(i.val+1)

def featureAt (w e : ℕ) (a : Fin m → ℕ → ℕ) (i : Fin m) (k : ℕ) : Poly :=
  if k < active i then feature 1 w e (a i k) else 0

def innerPoly (w e : ℕ) (a : Fin m → ℕ → ℕ) (i j : Fin m) : Poly :=
  ∑ k ∈ range (7*m), featureAt w e a i k * featureAt w e a j k

theorem truncate (w e : ℕ) (a : Fin m → ℕ → ℕ) {i j : Fin m} (h : j ≤ i) :
    (∑ k ∈ range (active j), feature 1 w e (a i k) * feature 1 w e (a j k)) =
      innerPoly w e a i j :=
  have hj : active j ≤ active i := Nat.mul_le_mul_left 7 (Nat.succ_le_succ h)
  have hn : active j ≤ 7*m := Nat.mul_le_mul_left 7 j.isLt
  calc
    _ = ∑ k ∈ range (active j), featureAt w e a i k * featureAt w e a j k :=
      sum_congr rfl fun k hk =>
        by rw [featureAt,featureAt,if_pos (mem_range.mp hk),if_pos ((mem_range.mp hk).trans_le hj)]
    _ = _ := sum_subset (range_mono hn) fun k _ h => by
      simp only [featureAt,if_neg (mem_range.not.mp h),mul_zero]

theorem inner_symm (w e : ℕ) (a : Fin m → ℕ → ℕ) (i j : Fin m) :
    innerPoly w e a i j = innerPoly w e a j i :=
  sum_congr rfl fun _ _ => mul_comm _ _

def innerEntry (w e : ℕ) (a : Fin m → ℕ → ℕ) (i j : Fin m) : Entry :=
  dot 1 w e (active j) (a i) (a j)

theorem inner_model (w e : ℕ) (hw : 1 ≤ w) (hu : w ≤ 480) (a : Fin m → ℕ → ℕ)
    {i j : Fin m} (h : j ≤ i) :
    Models params (innerEntry w e a i j) (innerPoly w e a i j) :=
  (dot_correct _ _ _ _ _ _ (by decide) hw hu).congr (truncate w e a h)

theorem positive {x : Vector6} {K : Fin m → Fin m → ℝ} (hk : Moment.Positive K)
    (w e : ℕ) (a : Fin m → ℕ → ℕ) :
    0 ≤ ∑ i, ∑ j, eval x (innerPoly w e a i j) * K i j :=
  have hp := sum_nonneg (s := range (7*m)) fun r _ =>
    hk (fun i => eval x (featureAt w e a i r))
  by simp only [innerPoly,map_sum,map_mul,sum_mul]
     exact hp.trans_eq (sum_comm.trans (sum_congr rfl fun i _ => sum_comm))

def lower (g : Fin m → Fin m → Entry) (w e : ℕ) (a : Fin m → ℕ → ℕ) (i j : Fin m) :=
  if j < i then (integer 2).times ((innerEntry w e a i j).times (g i j))
  else if j = i then (innerEntry w e a i j).times (g i j)
  else integer 0

variable [NeZero m]

def matrix (g : Fin m → Fin m → Entry) (w e : ℕ) (a : Fin m → ℕ → ℕ) : Entry :=
  sumF fun i => sumF fun j => lower g w e a i j

theorem matrix_correct {g : Fin m → Fin m → Entry} {x : Vector6} {K : Fin m → Fin m → ℝ}
    (hg : ∀ i j, ∃ p : Poly, Models params (g i j) p ∧ eval x p = K i j)
    (hk : Moment.Positive K) (hs : ∀ i j, K i j = K j i)
    (w e : ℕ) (hw : 1 ≤ w) (hu : w ≤ 480) (a : Fin m → ℕ → ℕ) :
    ∃ p : Poly, Models params (matrix g w e a) p ∧ 0 ≤ eval x p :=
  let f := fun i j => eval x (innerPoly w e a i j) * K i j
  have hf (i j) : f i j = f j i := by simp only [f,inner_symm w e a i j,hs i j]
  have h (i j) : ∃ p : Poly, Models params (lower g w e a i j) p ∧ eval x p = half f i j :=
    let ⟨p,hp,he⟩ := hg i j
    if h : j < i then
      ⟨_, by rw [lower,if_pos h]; exact Models.two.times ((inner_model w e hw hu a h.le).times hp),
       by rw [half,if_pos h,map_mul,map_mul,map_ofNat,he]⟩
    else if z : j = i then
      ⟨_, by rw [lower,if_neg h,if_pos z]; exact (inner_model w e hw hu a z.le).times hp,
       by rw [half,if_neg h,if_pos z,map_mul,he]⟩
    else ⟨0,by rw [lower,if_neg h,if_neg z]; exact Models.zero,
      by rw [half,if_neg h,if_neg z,map_zero]⟩
  let F := fun i j => (h i j).choose
  have hv (i j) : Models params (lower g w e a i j) (F i j) ∧ eval x (F i j) = half f i j :=
    (h i j).choose_spec
  ⟨∑ i, ∑ j, F i j,Models.sumF (fun i => Models.sumF fun j => (hv i j).1),
    by simp only [map_sum,(hv _ _).2,half_total f hf]
       exact positive hk w e a⟩

end T22.Six.Tri
