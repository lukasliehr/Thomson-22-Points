import T22.RefBiased
import T22.RefCheck

/-! Masked dense columns. Any input to the packing function yields a
nonnegative polynomial. Its numerical equality with the angular side
is checked separately, so no correctness hypothesis on the encoder enters. -/

noncomputable section
namespace T22.Labelled.Fast
open MvPolynomial T22.Labelled.Kronecker
open CAP.Wsos (Params sqSum nmon monoGo nth sqSum_exists spreadDot)

def pick (b : List (List ℕ)) (n : ℕ) : ℕ := (b.getD (n / 16) []).getD (n % 16) 0

def P : Params := { triples with d := 5, w0 := 48 }

def delta (b : ℕ) : ℕ := if b = 0 then 5 else if b = 7 then 3 else 4
def width (b : ℕ) : ℕ := if b = 0 then 55 else if b = 7 then 20 else 35

def col (code b : ℕ) : ℕ → ℕ :=
  let w := toBias (pick Factory.squareBlocks (8*(code/8)+b)) (width b * nmon (delta b))
  let ps := positions.getD (3*(code%8)+(delta b-3)) []
  fun i => spreadDot 48 (CAP.mask 48) ps
    (CAP.slot (48 * nmon (delta b)) w i) 0

def monomials (b : ℕ) : ℕ :=
  nth (monoGo P.W (P.W * P.k1) (P.W * P.k2) 6 1 1 1) (delta b)

def sq (code b : ℕ) : Entry :=
  let m := monomials b
  let z := nmon (delta b) * 2^47
  ⟨4^34,delta b + delta b,width b * (z*z),
    sqSum (CAP.mask 48 * m) (2^47*m) (col code b) (width b)⟩

theorem sq_correct (code b : ℕ) :
    ∃ F : Poly, Models triples (sq code b) F ∧ ∀ x : Vector3, 0 ≤ eval x F :=
  have hd : delta b ≤ 5 := by unfold delta; split_ifs <;> decide
  have hδ : delta b ≤ P.D := hd.trans (by decide)
  have ⟨G,hB,hV,hG⟩ := sqSum_exists P CAP.Wsos.layoutInj_10 (by decide) (by decide)
    (by decide) (by decide) (by decide) hδ (col code b) (width b)
  have hm : monomials b = CAP.Wsos.monoN P (delta b) :=
    CAP.Wsos.nth_monos P (Nat.lt_succ_of_le hd)
  have he : CAP.Wsos.ev triples G = (sq code b).num :=
    by simpa only [sq,hm] using! hV.symm
  have hs : liftZ G = C ((sq code b).den : ℝ) * (C (1/4^34:ℝ) * liftZ G) :=
    by rw [← mul_assoc,← C_mul]; norm_num [sq]
  ⟨C (1/4^34:ℝ) * liftZ G,⟨by norm_num [sq],G,hB,he,hs⟩,
    fun x => (by simpa only [map_mul,eval_C] using!
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4^34) (hG ((eval x).comp liftZ))))⟩

end T22.Labelled.Fast
