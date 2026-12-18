import T22.RankKronecker

/-! The integer Bernstein templates for a surface all use the same
binomial array. Additions preserve the equation without reading slots.
The size check is required only at the final tree. -/
noncomputable section
namespace T22.Moment.Cube
open CAP CAP.Bernstein

def params : Params :=
  ⟨11,168,60,0,2^126,0,2,1,1,0,2,1,1,0,2,1,1⟩

theorem pre : Pre params := ⟨by decide,by decide,by decide +kernel⟩

theorem room : rootBound params + 2*params.A * 2^(3*params.n) < 2^(params.V-1) :=
  by decide +kernel

def atPoint (x y z : ℝ) (k : ℕ) := ((if k = 0 then x else if k = 1 then y else z)+1)/2

def u (x y z : ℝ) (k : ℕ) := 1 - atPoint x y z k

def weights (x y z : ℝ) := hwω 11 (u x y z) (atPoint x y z)

theorem total_one (x y z : ℝ) : Phi 12 (weights x y z) (cJ 11) = 1 :=
  (Phi_cJ 11 (u x y z) (atPoint x y z)).trans (by simp [u])

structure Tile where
  cap : ℕ
  word : ℕ

def Tile.eval (a : Tile) (x y z v : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, a.word = packSum 168 1728 f ∧
    (∀ e, e < 1728 → f e ≤ 2*a.cap*cJ 11 e) ∧
    Phi 12 (weights x y z) f = a.cap + v

def Tile.add (a b : Tile) : Tile := ⟨Nat.add a.cap b.cap, Nat.add a.word b.word⟩
def Tile.neg (a : Tile) : Tile :=
  ⟨a.cap,Nat.sub (Nat.mul (Nat.mul 2 a.cap) (binomJ params)) a.word⟩
def Tile.nsmul (n : ℕ) (a : Tile) : Tile := ⟨Nat.mul n a.cap,Nat.mul n a.word⟩
def Tile.zsmul (z : ℤ) (a : Tile) : Tile :=
  if z < 0 then a.neg.nsmul z.natAbs else a.nsmul z.natAbs

def unit : Tile := ⟨1,Nat.mul 2 (binomJ params)⟩
def Tile.raise (a : Tile) :=
  Nat.add a.word (Nat.mul (Nat.sub params.A a.cap) (binomJ params))

def Tile.test (a : Tile) (t : Tree) :=
  Nat.ble a.cap params.A && treeOk params (offJ params) t a.raise

theorem binom_eq : binomJ params = packSum 168 1728 (cJ 11) := binomJ_eq params

namespace Tile
variable {x y z v q : ℝ} {a b : Tile}

theorem eval.add (ha : a.eval x y z v) (hb : b.eval x y z q) :
    (a.add b).eval x y z (v+q) :=
  let ⟨f,hf,hf',ef⟩ := ha
  let ⟨g,hg,hg',eg⟩ := hb
  ⟨fun i => f i + g i,
    (congrArg₂ (· + ·) hf hg).trans (packSum_add 168 1728 f g).symm,
    fun i hi => (Nat.add_le_add (hf' i hi) (hg' i hi)).trans_eq (show 2*a.cap*cJ 11 i + 2*b.cap*cJ 11 i = 2*(a.cap+b.cap)*cJ 11 i by ring),
    by rw [Phi_add,ef,eg]; change _ = ((a.cap+b.cap:ℕ):ℝ) + _; rw [Nat.cast_add]; ring⟩

theorem eval.neg (ha : a.eval x y z v) :
    a.neg.eval x y z (-v) :=
  let ⟨f,hf,hf',ef⟩ := ha
  ⟨fun i => 2*a.cap*cJ 11 i - f i,
    show 2*a.cap*binomJ params - a.word = _ from
      by rw [hf,binom_eq,← packSum_mul,packSum_sub _ _ _ _ hf'],
    fun _ _ => Nat.sub_le _ _,
    by rw [Phi_sub _ _ hf',Phi_smul,total_one,ef,Nat.cast_mul,Nat.cast_ofNat]; change _ = (a.cap:ℝ) + -v; ring⟩

theorem eval.nsmul (ha : a.eval x y z v) (n : ℕ) :
    (a.nsmul n).eval x y z (n*v) :=
  let ⟨f,hf,hf',ef⟩ := ha
  ⟨fun i => n * f i, (congrArg (n * ·) hf).trans (packSum_mul _ _ _ _).symm,
    fun i hi => (Nat.mul_le_mul_left n (hf' i hi)).trans_eq (show n*(2*a.cap*cJ 11 i) = 2*(n*a.cap)*cJ 11 i by ring),
    by rw [Phi_smul,ef]; change _ = ((n*a.cap:ℕ):ℝ) + _; rw [Nat.cast_mul,mul_add]⟩

theorem eval.zsmul (ha : a.eval x y z v) (n : ℤ) :
    (a.zsmul n).eval x y z (n*v) :=
  if h : n < 0 then
    have e : (n.natAbs : ℝ) = -(n:ℝ) := by
      simpa using congrArg (Int.cast (R := ℝ)) (Int.ofNat_natAbs_of_nonpos h.le)
    by simpa only [Tile.zsmul,h,if_true,e,neg_mul_neg] using ha.neg.nsmul n.natAbs
  else
    have e : (n.natAbs : ℝ) = (n:ℝ) := by
      simpa using congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg (le_of_not_gt h))
    by simpa only [Tile.zsmul,h,if_false,e] using ha.nsmul n.natAbs

theorem one (x y z : ℝ) : unit.eval x y z 1 :=
  ⟨fun i => 2*cJ 11 i,by change 2 * binomJ params = _; rw [binom_eq,packSum_mul],
    fun i _ => le_rfl,by rw [Phi_smul,total_one]; norm_num [unit]⟩

theorem eval.test (ha : a.eval x y z v) {t : Tree} (hc : a.test t = true)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : 0 ≤ v :=
  let ⟨f,hf,hf',ef⟩ := ha
  let ⟨hm,ht⟩ := (Bool.and_eq_true _ _).mp hc
  have hle : a.cap ≤ params.A := Nat.ble_eq.mp hm
  let g := fun i => f i + (params.A - a.cap) * cJ 11 i
  have hword : a.raise = packSum 168 1728 g :=
    by change a.word + (params.A-a.cap)*binomJ params = _; rw [hf,binom_eq,← packSum_mul,← packSum_add]
  have hsize (i : ℕ) (hi : i < 1728) : g i ≤ 2*params.A*cJ 11 i :=
    (Nat.add_le_add_right (hf' i hi) _).trans
      (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega))
  have hv (j : ℕ) : atPoint x y z j ∈ Set.Icc (0:ℝ) 1 :=
    by unfold atPoint; split_ifs <;> constructor <;> linarith [abs_le.mp hx,abs_le.mp hy,abs_le.mp hz]
  have hu : ∀ j, 0 ≤ u x y z j := fun j => sub_nonneg.mpr (hv j).2
  have hy' := (tree_good params pre t a.raise ht g hword hsize _ _ hu (fun j => (hv j).1)).1
  have hg : Phi 12 (weights x y z) g = params.A + v :=
    by unfold g; rw [Phi_add,Phi_smul,total_one,ef,Nat.cast_sub hle]; ring
  have hj : Jv params.n (u x y z) (atPoint x y z) = 1 := by simp [Jv,u]
  le_of_add_le_add_left ((show (params.A : ℝ) + 0 = params.A * Jv params.n (u x y z) (atPoint x y z) by rw [hj,add_zero,mul_one]).trans_le (hy'.trans_eq hg))

end Tile
end T22.Moment.Cube
