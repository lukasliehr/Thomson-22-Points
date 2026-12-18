import T22.RankWitness
import T22.RankLabels

/-!
# Executable rank witness check
Lean4CAP's finite loops enumerate the 22 rows and 484 entries. The
certificate supplies integer row bounds and the score threshold. The
checked sum of all positive excesses allows ties at the third score.
-/
noncomputable section
namespace T22.Rank

open Matrix Finset
open scoped Matrix
open Labels (vertex allV allV_sound allPairs allPairs_sound)


private def totalNat (f : ℕ → ℤ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i s => s + f i)

private theorem totalNat_eq (f : ℕ → ℤ) (n : ℕ) :
    totalNat f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [totalNat]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + f n) ih

def total (f : Label → ℤ) : ℤ := totalNat (fun i => f (vertex i)) 22

theorem total_eq (f : Label → ℤ) : total f = ∑ i, f i := by
  simp [total, totalNat_eq, Labels.vertex, Nat.mod_eq_of_lt (Fin.isLt _)]

def mm (A D : Raw) : Raw := Matrix.of fun i j => total fun k => A i k * D k j

theorem mm_eq (A D : Raw) : mm A D = A * D :=
  Matrix.ext fun i j => by simp [mm, total_eq, Matrix.mul_apply]

def rowCheck (A : Raw) : Bool :=
  allV fun i => decide (total (fun j => if j = i then 0 else |A i j|) ≤ A i i)

theorem rowCheck_sound {A : Raw} (h : rowCheck A = true) : dominant A :=
  fun i => by simpa only [total_eq, decide_eq_true_eq] using! allV_sound h i

def symmetry (A : Raw) : Bool := allPairs fun i j => A i j == A j i

theorem symmetry_sound {A : Raw} (h : symmetry A = true) : A.IsSymm :=
  Matrix.ext fun i j => eq_of_beq (allPairs_sound h j i)

namespace Witness

def net (w : Witness) : ℤ :=
  let val := total fun i => total fun j => if i < j then w.values i j else 0
  let tr := total fun i => w.Z i i
  let cost := 3*w.threshold + total fun i => max 0 (w.z i ^ 2 - w.threshold)
  (w.base + val + 2^14 * tr + 22 * 2^14 * w.shift - 22 * 2^37) * 2^11 - cost

theorem net_eq (w : Witness) : w.net = w.margin := by
  simp only [net, total_eq, margin, score, pairs, Matrix.trace, Matrix.diag_apply]

def check (w : Witness) : Bool :=
  symmetry w.Z &&
  (decide (0 < w.h) &&
  (decide (0 ≤ w.threshold) &&
  (rowCheck (mm w.B w.Bᵀ - w.h • (1 : Raw)) &&
  (rowCheck (w.h • diagonal w.z - mm (mm w.B (w.Z + w.shift • (1 : Raw))) w.Bᵀ) &&
   decide (0 < w.net)))))

theorem check_sound {w : Witness} (hc : w.check = true) : w.Valid :=
  have ht : symmetry w.Z = true ∧ 0 < w.h ∧ 0 ≤ w.threshold ∧
      rowCheck (lower w.B w.h) = true ∧
      rowCheck (upper w.B w.Z w.shift w.h w.z) = true ∧ 0 < w.margin := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq, mm_eq, lower, upper, net_eq] using hc
  let ⟨hs, hh, hp, hl, hu, hm⟩ := ht
  ⟨symmetry_sound hs, hh, hp, rowCheck_sound hl, rowCheck_sound hu, hm⟩

end Witness

/-- A compact encoding of signed arrays. Each digit has its own bias. -/
def unpack (n width k : ℕ) : ℤ :=
  Int.ofNat (Nat.land (Nat.shiftRight n (Nat.mul width k))
    (Nat.sub (Nat.shiftLeft 1 width) 1)) - Int.ofNat (Nat.shiftLeft 1 (Nat.sub width 1))

def unpackTable (n width : ℕ) : Raw :=
  Matrix.of fun i j => unpack n width (Nat.add (Nat.mul 22 i.val) j.val)

/-- Numerical proposals. Off-diagonal supports are stored in the upper triangle. -/
def proposal (B Z : ℕ) (s h : ℤ) (z : ℕ) (t c : ℤ) (values : ℕ) : Witness where
  B := unpackTable B 32
  Z := unpackTable Z 32
  shift := s
  h := h
  z := fun i => unpack z 64 i.val
  threshold := t
  base := c
  values := unpackTable values 64

end T22.Rank
