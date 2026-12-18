import T22.LocalStrongFastPair
import T22.RankZone

/-! The full 22 by 22 outer product in a single packed multiplication.
The input rows match the 16-bit layout of both the sieve and angular files.
Each result entry has a 2^35 bias and occupies 40 bits. -/
namespace T22.Packed.Fast
open CAP Finset
noncomputable section
set_option exponentiation.threshold 24000

def addUp (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j v => Nat.add v (f j)) n

def sparse (x : ℕ) :=
  Nat.land (Nat.mul x (ones 880 22)) (Nat.mul (mask 40) (ones 920 22))

def dense (n j : ℕ) : ℕ :=
  addUp 22 fun i => Nat.shiftLeft (slot 16 n (Nat.add (Nat.mul j 22) i)) (Nat.mul 40 i)

def gridOnes := Nat.mul (ones 40 22) (ones 920 22)

def product (x y : ℕ) :=
  Nat.sub (Nat.add (Nat.mul x y) (Nat.mul 2147483648 gridOnes))
    (Nat.mul 32768 (Nat.add (Nat.mul x (ones 920 22)) (Nat.mul (ones 40 22) y)))

def biasedGram (n start r : ℕ) :=
  Nat.add (Nat.mul (Nat.sub 34359738368 (Nat.mul 1073741824 r)) gridOnes)
    (addUp r fun j => frcN (dense n (Nat.add start j)) fun x => product x (sparse x))

theorem addUp_eq (n : ℕ) (f : ℕ → ℕ) : addUp n f = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => exact (congrArg (· + f n) ih).trans (sum_range_succ f n).symm

theorem repeat_eq {w : ℕ} (hw : 0 < w) (m a : ℕ) :
    a * ones w m = packSum w m (fun _ => a) := by
  rw [ones_eq w m hw, ← packSum_const]


theorem dense_rep (n r : ℕ) :
    dense n r = packSum 40 22 (fun j => slot 16 n (r*22+j)) := by
  simp only [dense, addUp_eq, Nat.add_eq, Nat.mul_eq, packSum]
  exact sum_congr rfl fun _ _ => Nat.shiftLeft_eq _ _

theorem dense_lt (n r : ℕ) : dense n r < 2^880 :=
  (dense_rep n r).trans_lt (packSum_lt _ _ _ (fun i _ =>
    (slot_lt 16 n (r*22+i)).trans (by decide : 2^16 < (2:ℕ)^40)))

theorem dense_slot (n r j : ℕ) (hj : j < 22) :
    slot 40 (dense n r) j = slot 16 n (r*22+j) := by
  rw [dense_rep,slot_packSum 40 22 _
    (fun i _ => (slot_lt 16 n (r*22+i)).trans (by decide)) j hj]

theorem dense_bound (n r j : ℕ) (hj : j < 22) : slot 40 (dense n r) j < 2^16 :=
  (dense_slot n r j hj).trans_lt (slot_lt _ _ _)

theorem mask_rep (w m k x : ℕ) (hk : k < w) (hx : x < 2^(w*m)) :
    x &&& (mask k * ones w m) =
      packSum w m (fun j => slot w x j % 2^k) :=
  let hmask : mask k < 2^w := by
    rw [mask_eq]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hk)
  let hab := packSum_and w m (slot w x) (fun _ => mask k)
    (fun i _ => slot_lt w x i) (fun _ _ => hmask)
  by simpa only [packSum_slot w m x hx, ← repeat_eq (Nat.zero_lt_of_lt hk),
    mask_eq, Nat.and_two_pow_sub_one_eq_mod] using hab

theorem shift_row (x j : ℕ) (hj : j < 22) :
    slot 40 (slot 880 x j) j = slot 40 x (23*j) := by
  rw [slot_eq 880, slot_mod 40 _ 22 j hj, show 880*j = 40*(22*j) by omega,
    slot_div 40 _ (22*j) j, show 22*j+j = 23*j by omega]

theorem low_word (x j : ℕ) : slot 920 x j % 2^40 = slot 40 x (23*j) := by
  rw [slot_eq, slot_eq, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 40 ≤ 920))]
  rw [show 920*j = 40*(23*j) by omega]

theorem sparse_eq (x : ℕ) (hx : x < 2^880) :
    sparse x = packSum 920 22 (slot 40 x) :=
  let y := x * ones 880 22
  let hy : y = packSum 880 22 (fun _ => x) := repeat_eq (by decide) _ _
  let hlt : y < 2^(920*22) :=
    lt_of_lt_of_le ((hy.trans_lt (packSum_lt _ _ _ (fun _ _ => hx))))
      (Nat.pow_le_pow_right (by decide) (by decide))
  (mask_rep 920 22 40 y (by decide) hlt).trans
    (packSum_congr _ _ fun j hj =>
      (low_word y j).trans ((shift_row y j hj).symm.trans
        (by rw [hy, slot_packSum 880 22 _ (fun _ _ => hx) j hj])))


def mat (f : ℕ → ℕ → ℕ) :=
  packSum 920 22 (fun j => packSum 40 22 (fun i => f i j))

variable {f g : ℕ → ℕ → ℕ}

theorem mat_add (f g : ℕ → ℕ → ℕ) :
    mat (fun i j => f i j + g i j) = mat f + mat g := by
  simp only [mat, packSum_add]

theorem mat_mul (a : ℕ) (f : ℕ → ℕ → ℕ) :
    mat (fun i j => a * f i j) = a * mat f := by
  simp only [mat, packSum_mul]

theorem mat_congr (h : ∀ i j, i < 22 → j < 22 → f i j = g i j) :
    mat f = mat g :=
  packSum_congr _ _ (fun j hj => packSum_congr _ _ fun i hi => h i j hi hj)

theorem mat_sub (h : ∀ i j, i < 22 → j < 22 → g i j ≤ f i j) :
    mat f - mat g = mat (fun i j => f i j - g i j) :=
  Nat.sub_eq_of_eq_add
    ((mat_congr fun i j hi hj => (Nat.sub_add_cancel (h i j hi hj)).symm).trans
      (mat_add _ g))

theorem mat_outer (x y : ℕ → ℕ) :
    mat (fun i j => x i * y j) = packSum 40 22 x * packSum 920 22 y := by
  simp only [mat, packSum, sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mat_one : mat (fun _ _ => 1) = gridOnes := by
  simpa only [one_mul, ones_eq 40 22 (by decide), ones_eq 920 22 (by decide)]
    using (mat_outer (fun _ => 1) (fun _ => 1)).trans (show _ = gridOnes by rw [gridOnes, ones_eq 40 22 (by decide), ones_eq 920 22 (by decide)]; rfl)

def entry (x y : ℕ) := x*y + 2147483648 - 32768*(x+y)

theorem uncompensated {x y : ℕ} (hx : x < 2^16) (hy : y < 2^16) :
    32768*(x+y) ≤ x*y + 2147483648 :=
  let hx' : (x : ℤ) ≤ 65536 := by omega
  let hy' : (y : ℤ) ≤ 65536 := by omega
  let hxy := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')
  let hpos : 0 ≤ (x : ℤ)*y := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let he : (32768:ℤ)*(x+y) ≤ (x:ℤ)*y + 2147483648 := by linarith only [hxy,hpos]
  by exact_mod_cast he


theorem entry_cast {x y : ℕ} (hx : x < 2^16) (hy : y < 2^16) :
    (entry x y : ℤ) = ((x:ℤ)-32768)*((y:ℤ)-32768)+1073741824 := by
  simp only [entry, Nat.cast_sub (uncompensated hx hy), Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

theorem entry_bound {x y : ℕ} (hx : x < 2^16) (hy : y < 2^16) :
    entry x y < 2^33 :=
  let h := Nat.mul_lt_mul_of_lt_of_lt hx hy
  show x*y + 2147483648 - 32768*(x+y) < 2^33 from by omega

def row (n r : ℕ) := slot 40 (dense n r)

theorem row_rep (n r : ℕ) : packSum 40 22 (row n r) = dense n r :=
  packSum_slot _ _ _ (dense_lt n r)

theorem product_eq (n r : ℕ) :
    product (dense n r) (sparse (dense n r)) =
      mat (fun i j => entry (row n r i) (row n r j)) :=
  let x := row n r
  let y := dense n r
  let z := sparse y
  let h1 : mat (fun i j => x i * x j) = y * z :=
    (mat_outer x x).trans (congrArg₂ (· * ·) (row_rep n r) (sparse_eq y (dense_lt n r)).symm)
  let h2 : mat (fun i _ => x i) = y * ones 920 22 :=
    by simpa only [mul_one, row_rep n r, ones_eq 920 22 (by decide), x, y]
      using mat_outer (row n r) (fun _ => 1)
  let h3 : mat (fun _ j => x j) = ones 40 22 * z :=
    by simpa only [one_mul, ones_eq 40 22 (by decide)] using
      (mat_outer (fun _ => 1) x).trans
        (congrArg (fun q => packSum 40 22 (fun _ => 1) * q) (sparse_eq y (dense_lt n r)).symm)
  let h4 : mat (fun _ _ => 2147483648) = 2147483648 * gridOnes :=
    by simpa only [mul_one] using
      (mat_mul 2147483648 (fun _ _ => 1)).trans (congrArg (2147483648 * ·) mat_one)
  let hs := mat_sub (f := fun i j => x i * x j + 2147483648)
    (g := fun i j => 32768 * (x i + x j))
    (fun i j hi hj => uncompensated (dense_bound n r i hi) (dense_bound n r j hj))
  by
    rw [mat_add, mat_mul, mat_add, h1, h2, h3, h4] at hs
    exact hs


theorem mat_const (a : ℕ) : mat (fun _ _ => a) = a * gridOnes := by
  simpa only [mul_one] using (mat_mul a (fun _ _ => 1)).trans (congrArg (a * ·) mat_one)

theorem mat_sum (r : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    mat (fun i j => ∑ k ∈ range r, f k i j) = ∑ k ∈ range r, mat (f k) := by
  simp only [mat, packSum_sum]

theorem slot_row (x i j : ℕ) (hi : i < 22) :
    slot 40 (slot 920 x j) i = slot 40 x (i + 23*j) := by
  rw [slot_eq 920, slot_mod 40 _ 23 i (by omega), show 920*j = 40*(23*j) by omega,
    slot_div 40 _ (23*j) i, Nat.add_comm (23*j) i]

theorem slot_mat (h : ∀ i j, i < 22 → j < 22 → f i j < 2^40)
    (i j : ℕ) (hi : i < 22) (hj : j < 22) : slot 40 (mat f) (i + 23*j) = f i j :=
  let hrow : ∀ j, j < 22 → (packSum 40 22 fun i => f i j) < 2^920 := fun j hj =>
    (packSum_lt _ _ _ fun i hi => h i j hi hj).trans_le
      (Nat.pow_le_pow_right (by decide) (by decide))
  by rw [← slot_row _ i j hi, mat, slot_packSum 920 22 _ hrow j hj,
    slot_packSum 40 22 _ (fun i hi => h i j hi hj) i hi]

def gramEntries (n start r i j : ℕ) :=
  (34359738368 - 1073741824*r) +
    ∑ k ∈ range r, entry (row n (start+k) i) (row n (start+k) j)

theorem biasedGram_eq (n start r : ℕ) :
    biasedGram n start r = mat (gramEntries n start r) := by
  exact
    let C := 34359738368 - 1073741824*r
    let h := fun k i j => entry (row n (start+k) i) (row n (start+k) j)
    let f := fun k => frcN (dense n (start+k)) (fun x => product x (sparse x))
    let he : ∀ k, f k = mat (h k) := fun k =>
      (force (dense n (start+k)) (fun x => product x (sparse x))).trans (product_eq n (start+k))
    let hs : addUp r f = mat (fun i j => ∑ k ∈ range r, h k i j) :=
      (addUp_eq r f).trans ((sum_congr rfl fun k _ => he k).trans (mat_sum r h).symm)
    (congrArg₂ (· + ·) (mat_const C).symm hs).trans
      (mat_add (fun _ _ => C) (fun i j => ∑ k ∈ range r, h k i j)).symm

theorem gramEntries_lt (n start r : ℕ) (hr : r ≤ 22)
    (i j : ℕ) (hi : i < 22) (hj : j < 22) :
    gramEntries n start r i j < 2^40 :=
  let hsum : (∑ k ∈ range r, entry (row n (start+k) i) (row n (start+k) j))
      ≤ (∑ _ ∈ range r, (2:ℕ)^33) :=
    sum_le_sum fun k _ =>
      (entry_bound (dense_bound n (start+k) i hi) (dense_bound n (start+k) j hj)).le
  by
    simp only [sum_const, card_range, smul_eq_mul] at hsum
    exact (show (34359738368 - 1073741824*r) + _ < 2^40 from by omega)


theorem row_entry (n r : ℕ) (i j : Fin 22) :
    (entry (row n r i) (row n r j) : ℤ) =
    ((row n r i : ℤ) - 32768) * ((row n r j : ℤ) - 32768) + 1073741824 :=
  entry_cast (dense_bound n r _ i.isLt) (dense_bound n r _ j.isLt)

theorem gramEntries_cast (n start r : ℕ) (hr : r ≤ 22) (i j : Fin 22) :
    (gramEntries n start r i.val j.val : ℤ) = 34359738368 +
      ∑ k : Fin r, ((row n (start+k) i:ℤ)-32768)*((row n (start+k) j:ℤ)-32768) := by
  simp only [gramEntries, Nat.cast_add, Nat.cast_sub (by omega : 1073741824*r ≤ 34359738368),
    Nat.cast_sum, Nat.cast_ofNat, Nat.cast_mul, row_entry n _ i j, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    ((row n (start+k) i:ℤ)-32768)*((row n (start+k) j:ℤ)-32768)) r]
  ring




theorem gram_cast {n s r : ℕ} (hr : r ≤ 22) (i j : Fin 22) :
    (slot 40 (biasedGram n s r) (i.val + 23*j.val) : ℤ) = 34359738368 +
      ∑ k : Fin r, ((slot 16 n ((s+k.val)*22+i.val):ℤ)-32768)*
        ((slot 16 n ((s+k.val)*22+j.val):ℤ)-32768) := by
  rw [biasedGram_eq, slot_mat (gramEntries_lt _ _ _ hr) i j i.isLt j.isLt,
    gramEntries_cast _ _ _ hr i j]
  simp only [row, dense_slot _ _ _ i.isLt, dense_slot _ _ _ j.isLt]

def diag (G : ℕ) := addUp 22 fun i => slot 40 G (Nat.mul 24 i)

theorem diag_cast {n s r : ℕ} (hr : r ≤ 22) :
    (diag (biasedGram n s r) : ℤ) = 22 * 34359738368 +
      ∑ i : Fin 22, ∑ k : Fin r, ((slot 16 n ((s+k.val)*22+i.val):ℤ)-32768)^2 := by
  rw [diag, addUp_eq, ← Fin.sum_univ_eq_sum_range]
  simp only [Nat.cast_sum, Nat.mul_eq, show ∀ i : ℕ, 24*i = i+23*i from fun i => by omega,
    gram_cast hr, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, sq]

end
end T22.Packed.Fast
