import T22.ForcePlainTables
import T22.ForceCrossSigned

/-! Exact rational programs evaluated on a normalized pair coordinate.
Off the endpoints no assumption about positivity of a square root is needed. -/
noncomputable section
namespace T22.ForcePlain
open ForceCross (R cheb cheb_val)
open ForceCross.Code (sigma sigma_val zpoly zpoly_val circ circ_val)
open Finset CAP.Wsos Two

abbrev Index := Fin 3

theorem width (i : Index) : 0 < ForceBern.width (span i) := by fin_cases i <;> decide

def Allowed (i : Index) (x : ℝ) := (span i).contains x

theorem covers (x : ℝ) (h : x ∈ Set.Icc (-1:ℝ) 0.795) : ∃ i, Allowed i x :=
  if h₀ : x ≤ -0.282 then
    ⟨0,by norm_num [Allowed,span,ForceBern.Span.contains]; constructor <;> linarith [h.1]⟩
  else if h₁ : x ≤ 0.435 then
    ⟨1,by norm_num [Allowed,span,ForceBern.Span.contains]; constructor <;> linarith⟩
  else
    ⟨2,by norm_num [Allowed,show span 2 = ⟨435,795⟩ by rfl,ForceBern.Span.contains]; constructor <;> linarith [h.2]⟩

theorem subset {i : Index} {x : ℝ} (h : Allowed i x) : x ∈ Set.Icc (-1:ℝ) 0.795 := by
  fin_cases i <;> norm_num [Allowed,span,ForceBern.Span.contains] at h <;>
    exact ⟨by linarith [h.1],by linarith [h.2]⟩

def s52 (z : ℤ) := R.divide (R.int z) (2^52)
def s56 (z : ℤ) := R.divide (R.int z) (2^56)

@[simp] theorem s52_val (z : ℤ) (a b c : ℝ) : (s52 z).val a b c = (z:ℝ)/2^52 := by
  rw [s52,R.val_div _ _ (show 0 < (2^52:ℕ) by decide),R.val_int,Nat.cast_pow,Nat.cast_ofNat]

@[simp] theorem s56_val (z : ℤ) (a b c : ℝ) : (s56 z).val a b c = (z:ℝ)/2^56 := by
  rw [s56,R.val_div _ _ (show 0 < (2^56:ℕ) by decide),R.val_int,Nat.cast_pow,Nat.cast_ofNat]

def polyR (p : List ℤ) (x : R) := R.sum (fun j => s56 (p.getD j 0) * cheb x j) p.length

@[simp] theorem poly_val (p : List ℤ) (x : R) (a b c : ℝ) :
    (polyR p x).val a b c = poly p (x.val a b c) := by
  simp only [polyR,poly,R.val_sum,R.val_mul,s56_val,cheb_val]

def normR (t : R) := R.divide (R.nat 400*t+R.nat 41) 359

@[simp] theorem norm_val (x : R) (a b c : ℝ) :
    (normR x).val a b c = Two.arg (x.val a b c) := by
  simp [normR, R.val_div _ _ (by decide : 0 < 359), Two.arg]

def localR (i : Index) (t : R) :=
  R.nat 2 * R.divide (R.nat 1000*t - R.int (span i).l)
    (ForceBern.width (span i)).toNat - R.nat 1

@[simp] theorem local_val (i : Index) (t : R) (a b c : ℝ) :
    (localR i t).val a b c = coord i (t.val a b c) := by
  have hm : (((ForceBern.width (span i)).toNat:ℕ):ℝ) = (ForceBern.width (span i):ℝ) :=
    by exact_mod_cast Int.toNat_of_nonneg (width i).le
  have ha : 0 < (ForceBern.width (span i)).toNat := by have := width i; omega
  simp only [localR,coord,ForceBern.Span.coord,R.val_sub,R.val_mul,R.val_int,
    R.val_nat,R.val_div _ _ ha,hm,Nat.cast_ofNat,Nat.cast_one]

def sumR {n : ℕ} (g : Fin n → R) :=
  R.sum (fun j => if h : j < n then g ⟨j,h⟩ else R.nat 0) n

@[simp] theorem sumR_val {n : ℕ} (g : Fin n → R) (a b c : ℝ) :
    (sumR g).val a b c = ∑ j, (g j).val a b c := by
  simpa only [sumR,R.val_sum,apply_dite (fun p : R => p.val a b c),R.val_nat,Nat.cast_zero] using
    (Finset.sum_fin_eq_sum_range (fun j => (g j).val a b c)).symm

def matrixR (b : Block) (i j : Fin b.par.n) :=
  R.divide (R.int (CAP.PSD.gram b.par b.rows i j)) (2^53)

@[simp] theorem matrix_val (b : Block) (i j : Fin b.par.n) (x y z : ℝ) :
    (matrixR b i j).val x y z = b.matrix i j := by
  simp only [matrixR,R.val_div _ _ (show 0 < (2^53:ℕ) by decide),R.val_int,Nat.cast_pow,
    Nat.cast_ofNat, Block.matrix, Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
  ring

def baseR (b : Block) (m : Mode) (u : R) (j : Fin b.par.n) :=
  if j.val < 16-m.val then cheb u j.val else R.nat 0

def dotR (b : Block) (m : Mode) (u v : R) :=
  sumR fun i => baseR b m u i * sumR fun j => matrixR b i j * baseR b m v j

theorem dot_val (b : Block) (m : Mode) {u v : R} {x y z r s : ℝ}
    (hu : u.val x y z = Two.arg r) (hv : v.val x y z = Two.arg s) :
    (dotR b m u v).val x y z = pairing b (basis b m r) (basis b m s) := by
  simp only [dotR, baseR, sumR_val, R.val_mul, matrix_val,
    apply_ite (fun p : R => p.val x y z),cheb_val,R.val_nat,Nat.cast_zero,hu,hv,
    pairing,basis,dotProduct,Matrix.mulVec]

def rootR (w : Witness) (a b z u v : R) :=
  sigma 16 fun m => circ a b z m.val * dotR (block w m) m u v

theorem root_val (w : Witness) (a b z : R) {u v : R} {x y t : ℝ}
    (hu : u.val x y t = Two.arg (a.val x y t)) (hv : v.val x y t = Two.arg (b.val x y t)) :
    (rootR w a b z u v).val x y t = root w (a.val x y t) (b.val x y t) (z.val x y t) := by
  simp only [rootR,root,sigma_val,R.val_mul,circ_val,dot_val _ _ hu hv]

def multR (w : Witness) (u : R) :=
  sigma 15 fun j => s52 (w.force.getD j.val 0)*cheb u j.val

theorem mult_val (w : Witness) {u : R} {x y z r : ℝ} (hu : u.val x y z = Two.arg r) :
    (multR w u).val x y z = multiplier w r := by
  simp only [multR,sigma_val,R.val_mul,s52_val,cheb_val,multiplier,hu]

def weightR (w : Witness) (n : ℕ) := s52 (w.leg.getD n 0)

@[simp] theorem weight_val (w : Witness) (n : ℕ) (x y z : ℝ) :
    (weightR w n).val x y z = weight w n := by simp [weightR,weight]

def zonalR (w : Witness) (u : R) :=
  sigma 16 fun k => weightR w k.val * zpoly u (k.val+1)

@[simp] theorem zonal_val (w : Witness) (u : R) (x y z : ℝ) :
    (zonalR w u).val x y z = zonal w (u.val x y z) := by
  simp only [zonalR,zonal,sigma_val,R.val_mul,weight_val,zpoly_val]

end T22.ForcePlain
