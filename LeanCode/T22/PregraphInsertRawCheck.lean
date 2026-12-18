import T22.PregraphCode
import T22.PregraphInsertTable
import T22.ForcePlainMove
import T22.ForceLanes

/-! Four physical-coordinate kernels. Pull each angular recurrence
outside the sum over factor columns. Normalized coordinates are
written in lowest terms to keep the Kronecker budget small. -/
noncomputable section
namespace T22.Pregraph.Insert.Raw
open CAP CAP.Bernstein Finset
open ForceCross (R stretch)
open ForceCross.Code (sigma sigma_val circ circ_val)
open T22.Force.Poly
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def angular (a b : Bool) (x y z : ℝ) :=
  2 * rowInsert.kernel ⟨a,x⟩ ⟨a,y⟩ ⟨b,z⟩ +
  2 * rowInsert.kernel ⟨a,y⟩ ⟨b,z⟩ ⟨a,x⟩ +
  2 * rowInsert.kernel ⟨b,z⟩ ⟨a,x⟩ ⟨a,y⟩

def arg (a : Bool) (x : R) :=
  if a then R.divide (R.nat 2000*x-R.nat 1129) 461
  else R.divide (R.nat 80*x+R.nat 21) 59

theorem arg_val (a : Bool) (X : R) (x y z : ℝ) :
    (arg a X).val x y z = Side.normArg ⟨a,X.val x y z⟩ := by
  cases a <;> norm_num [arg,Side.normArg,box,ForceBern.Span.coord,ForceBern.width,
    R.val_div _ _ (show 0 < 461 by decide),R.val_div _ _ (show 0 < 59 by decide)] <;> ring

def colR (a : Bool) (u : R) (m : Fin 17) (r : Fin 25) :=
  poly (coeffs (rowInsert.roots.getD m.val ([],[])) a r.val) u

def pair (a b : Bool) (x y z : R) :=
  let u := arg a x
  let v := arg b y
  sigma 17 fun m =>
    (sigma 25 fun r => colR a u m r * colR b v m r) * circ x y z m.val

theorem pair_val (a b c : Bool) (X Y Z : R) (x y z : ℝ) :
    (pair a b X Y Z).val x y z =
      rowInsert.kernel ⟨a,X.val x y z⟩ ⟨b,Y.val x y z⟩ ⟨c,Z.val x y z⟩ := by
  simp only [pair,sigma_val,R.val_mul,circ_val,colR,poly_val,arg_val,
    Data.kernel,Data.amp,col,sum_mul]

def form (a b : Bool) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  R.nat 2*pair a a x y z + R.nat 2*pair a b y z x + R.nat 2*pair b a z x y

theorem form_val (a b : Bool) (x y z : ℝ) :
    (form a b).val x y z = angular a b x y z := by
  simp only [form,angular,R.val_add,R.val_mul,R.val_nat,Nat.cast_ofNat,
    pair_val a a b, pair_val a b a, pair_val b a a, R.val_var]
  rfl

theorem checked {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

def plain (v h : ℕ) : Params :=
  ⟨16,v,h,0,1,0,1,0,1,0,1,0,1,0,1,0,1⟩

theorem unchanged {v h x : ℕ} (hv : 0 < v) (hh : h < v)
    (hx : dataOk (plain 1536 h) x = true)
    (hy : dataOk (plain v h) (ForceBern.repack 1536 v 13 4913 x) = true)
    (a b c : ℝ) :
    pEval (plain v h) (ForceBern.repack 1536 v 13 4913 x) a b c =
      pEval (plain 1536 h) x a b c := by
  let y := ForceBern.repack 1536 v 13 4913 x
  have hp : Rep 1536 16 x (slot 1536 x) (2^h) :=
    (data_rep (plain 1536 h) x (show 1 ≤ 1536 by decide) hx).1
  have hq : Rep v 16 y (slot v y) (2^h) := (data_rep (plain v h) y hv hy).1
  have hs : packSum v 4913 (slot 1536 x) = y := by
    rw [← ForceBern.repack_spec 1536 v 13 4913 _ (by decide)
      (fun i _ => slot_lt 1536 x i)]
    exact congrArg (ForceBern.repack 1536 v 13 4913) hp.1.symm
  have hn : ∀ i < 4913, slot 1536 x i < 2^v := fun i hi =>
    (hp.2 i hi).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hh)
  have hfg := packSum_injective v 4913 (slot v y) (slot 1536 x)
    (fun i _ => slot_lt _ _ _) hn (hq.1.symm.trans hs.symm)
  rw [← ForcePlain.Move.data_eval,← ForcePlain.Move.data_eval]
  exact congrArg (fun t : ℝ => t - Phi 17 (hwω 16 (fun _ => 1) (ForcePlain.Move.xyz a b c))
    (fun _ => 2^(h-1))) (Phi_congr 17 (hwω 16 (fun _ => 1) (ForcePlain.Move.xyz a b c)) hfg)

theorem from_form {a b : Bool} {v h x d : ℕ} (hv : 0 < v) (hh : h < v) (hd : 0 < d)
    (hx : dataOk (plain 1536 h) x = true)
    (hy : dataOk (plain v h) (ForceBern.repack 1536 v 13 4913 x) = true)
    (he : (form a b).agreesR (plain v h) (ForceBern.repack 1536 v 13 4913 x) d = true)
    (u t s : ℝ) :
    angular a b u t s = pEval (plain 1536 h) x u t s / (d:ℝ) := by
  rw [← form_val,R.agreesR_sound hd he,unchanged hv hh hx hy]

end T22.Pregraph.Insert.Raw
