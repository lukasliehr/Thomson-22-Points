import T22.DirectIncome

/-! Eight-bit slots encode a 22-bit neighborhood. A product by the
packed vector of ones counts the common contacts at both ends of a pair. -/
noncomputable section
namespace T22.Rank.Direct.Fast
open CAP CAP.PSD Finset Labels

def count (w : ℕ) := dotP 8 22 w (ones 8 22)
def encode (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k r => Nat.add r (Nat.shiftLeft (f k) (Nat.mul 8 k)))
def bits (q : ℕ) (i : Label) (j : ℕ) := (edge q i (vertex j)).toNat
def nbr (q : ℕ) (i : Label) := encode (bits q i) 22

theorem encode_eq (f : ℕ → ℕ) (n : ℕ) : encode f n = packSum 8 n f := by
  induction n with
  | zero => simp [encode, packSum_zero]
  | succ n ih =>
    rw [show encode f (n+1) = encode f n + (f n <<< (8*n)) from rfl, ih, Nat.shiftLeft_eq,
      packSum, packSum, sum_range_succ]

theorem count_eq (f : ℕ → ℕ) (hh : ∀ i, f i < 2) :
    count (packSum 8 22 f) = ∑ k : Label, f k.val :=
  have h (i) (_ : i < 22) : f i < 2^8 := (hh i).trans (by decide)
  have hs (i) (hi : i < 22) : slot 8 (packSum 8 22 f) i = f i := slot_packSum 8 22 f h i hi
  have hb (i) (hi : i < 22) : slot 8 (packSum 8 22 f) i < 2^1 := (hs i hi).trans_lt (hh i)
  have hu := dotP_ones 8 22 1 5 _ (by decide) (by decide) (by decide) (packSum_lt 8 22 f h) hb
  by
    rw [← Fin.sum_univ_eq_sum_range] at hu
    exact hu.trans (sum_congr rfl fun i _ => hs i i.isLt)

theorem small (q : ℕ) (i : Label) (j : ℕ) : bits q i j < 2 := by
  unfold bits
  cases edge q i (vertex j) <;> decide

theorem deg_eq (q : ℕ) (i : Label) : count (nbr q i) = degree q i := by
  rw [nbr, encode_eq, count_eq _ (small q i), degree_eq]
  simp [bits, vertex, Nat.mod_eq_of_lt (Fin.isLt _)]

theorem common_eq' (q : ℕ) (i j : Label) :
    count (Nat.land (nbr q i) (nbr q j)) = common q i j :=
  have h (k) (t : Label) : bits q t k < 2^8 := (small q t k).trans (by decide)
  have h1 (k : ℕ) :
      (bits q i k &&& bits q j k) = (edge q i (vertex k) && edge q j (vertex k)).toNat := by
    unfold bits
    cases edge q i (vertex k) <;> cases edge q j (vertex k) <;> decide
  have h2 (k : ℕ) : (bits q i k &&& bits q j k) < 2 := by
    rw [h1]
    cases edge q i (vertex k) && edge q j (vertex k) <;> decide
  by
    rw [nbr, nbr, encode_eq, encode_eq, Nat.land_eq, packSum_and _ _ _ _ (fun k _ => h k i)
      (fun k _ => h k j), count_eq _ h2, common_eq]
    simp only [h1,vertex,Nat.mod_eq_of_lt (Fin.isLt _)]

end T22.Rank.Direct.Fast
