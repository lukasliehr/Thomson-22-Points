import T22.TwoWave
import T22.ForcePlainCode

/-! A mode marker selects just one row and one column in a bordered
Gram matrix. Its index can also be out of range, in which case its
contribution is zero. No witness-specific side conditions are needed. -/
noncomputable section
namespace T22.Two.FeeFit
open Finset ForcePlain
open T22.ForceCross (R)

def sideR (w : Witness) (m : Mode) :=
  R.divide (R.nat (((Nat.sqrt (10^36 / (10^6-w.endpoint.natAbs^2)))^m.val * 2^56 /
    (10^15)^m.val : ℕ))) (2^56)

theorem side_val (w : Witness) (m : Mode) (x y z : ℝ) :
    (sideR w m).val x y z = side w m := by
  rw [sideR,R.val_div _ _ (show 0 < (2^56:ℕ) by decide), R.val_nat, Nat.cast_pow, Nat.cast_ofNat]
  rfl

def seek (w : Witness) (b : Block) (m : Mode) (q : ℕ) (f : Fin b.par.n → R) :=
  if hi : 16+q-m.val < b.par.n then sideR w m * f ⟨16+q-m.val,hi⟩ else R.nat 0

theorem seek_val (w : Witness) (b : Block) (m : Mode) (q : ℕ) (f : Fin b.par.n → R)
    (x y z : ℝ) :
    (seek w b m q f).val x y z =
      ∑ i, marker w b m q i * (f i).val x y z := by
  have hm : m.val < 16 := m.isLt
  unfold seek
  split_ifs with hi
  · let j : Fin b.par.n := ⟨16+q-m.val,hi⟩
    have he (i : Fin b.par.n) : i.val + m.val = 16 + q ↔ i = j := by
      rw [Fin.ext_iff]; dsimp only [j]; omega
    rw [R.val_mul,side_val]
    change side w m * (f j).val x y z = _
    simp [marker,he]
  · have he (i : Fin b.par.n) : i.val + m.val ≠ 16 + q := by omega
    simp [marker,he]

def borderR (w : Witness) (m : Mode) (q : ℕ) (t : R) :=
  let b := block w m
  seek w b m q fun i => sumR fun j =>
    (matrixR b i j + matrixR b j i) * baseR b m (normR t) j

theorem basis_val (b : Block) (m : Mode) (t : R) (j : Fin b.par.n) (x y z : ℝ) :
    (baseR b m (normR t) j).val x y z = basis b m (t.val x y z) j := by
  unfold baseR basis
  split_ifs <;> simp [norm_val]

theorem border_sum (b : Block) (v e : Vec b) :
    (∑ i, e i * ∑ j, (b.matrix i j + b.matrix j i) * v j) = J b v e := by
  have H : (∑ i, ∑ j, e i * (b.matrix j i * v j)) = ∑ i, ∑ j, v i * (b.matrix i j * e j) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [J,pairing,dotProduct,Matrix.mulVec,add_mul,sum_add_distrib,mul_add,mul_sum]
  rw [H,add_comm]

theorem border_val (w : Witness) (m : Mode) (q : ℕ) (t : R) (x y z : ℝ) :
    (borderR w m q t).val x y z =
      J (block w m) (basis (block w m) m (t.val x y z)) (marker w (block w m) m q) := by
  simp only [borderR,seek_val,sumR_val,R.val_mul,R.val_add,matrix_val,basis_val,border_sum]

end T22.Two.FeeFit
