import T22.ForcePlainDesc
import T22.ForcePlainProgram

/-! Simultaneous affine substitution from the common angular polynomial
to one product chart. The integer width check prevents carries when
combining that polynomial with the radial residual. -/
noncomputable section
namespace T22.ForcePlain.Move
open CAP CAP.Bernstein

def source (p : Params) (h : ℕ) : Params :=
  ⟨p.n,p.V,h,0,1,0,1,0,1,0,1,0,1,0,1,0,1⟩

def window (p : Params) (h : ℕ) (i j k : Index) : Params :=
  let a := span i
  let b := span j
  let c := span k
  ⟨p.n,p.V,h,0,1,
    a.l.toNat,(ForceBern.width a).toNat,(-a.l).toNat,1000,
    b.l.toNat,(ForceBern.width b).toNat,(-b.l).toNat,1000,
    c.l.toNat,(ForceBern.width c).toNat,(-c.l).toNat,1000⟩

theorem arg_eq (i : Index) (x : ℝ) :
    (((span i).l.toNat:ℝ) + (ForceBern.width (span i)).toNat*x - (-(span i).l).toNat) / 1000 =
      ForceBern.arg (span i) x :=
  have h : (((span i).l.toNat:ℝ) - (-(span i).l).toNat) = (span i).l := by
    simpa only [Int.cast_sub,Int.cast_natCast] using
      congrArg ((↑) : ℤ → ℝ) (Int.toNat_sub_toNat_neg (span i).l)
  have h' : ((ForceBern.width (span i)).toNat:ℝ) = (ForceBern.width (span i):ℝ) :=
    by exact_mod_cast Int.toNat_of_nonneg (width i).le
  by rw [ForceBern.arg, h']; linarith only [h]

def bias (p : Params) : ℕ :=
  Nat.mul (Nat.shiftLeft 1 (Nat.sub p.aH 1)) (ones p.V (cube p.n))

structure Agreement (p q r : Params) (x y z a b c : ℕ) : Prop where
  pos : 1 ≤ p.V
  xs : dataOk p x = true
  ys : dataOk q y = true
  zs : dataOk r z = true
  room : rootBound r < 2^(p.V-1)
  budget : a * 2^p.aH + b * 2^q.aH + c * rootBound r < 2^p.V
  word : a*x + b*bias q + c*(CAP.Bernstein.root r z).1 =
    a*bias p + b*y + c*(CAP.Bernstein.root r z).2

def accepts (p q r : Params) (x y z a b c : ℕ) : Bool :=
  Nat.ble 1 p.V && dataOk p x && dataOk q y && dataOk r z &&
    Nat.blt (rootBound r) (1 <<< (p.V-1)) &&
    Nat.blt (a * (1 <<< p.aH) + b * (1 <<< q.aH) + c * rootBound r) (1 <<< p.V) &&
    Nat.beq (a*x + b*bias q + c*(CAP.Bernstein.root r z).1)
      (a*bias p + b*y + c*(CAP.Bernstein.root r z).2)

theorem agreed {p q r : Params} {x y z a b c : ℕ} (h : accepts p q r x y z a b c = true) :
    Agreement p q r x y z a b c := by
  simp only [accepts,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.one_shiftLeft] at h
  obtain ⟨⟨⟨⟨⟨⟨hp,hx⟩,hy⟩,hz⟩,hr⟩,hb⟩,hw⟩ := h
  exact ⟨hp,hx,hy,hz,hr,hb,Nat.eq_of_beq_eq_true hw⟩

theorem sum3_eq {V n m h k X Y Z U T L a b c : ℕ} {f g p q r s : ℕ → ℕ}
    (hx : Rep V n X f m) (hy : Rep V n Y g h) (hz : Rep V n Z p k)
    (hu : Rep V n U q m) (ht : Rep V n T r h) (hl : Rep V n L s k)
    (hb : a*m+b*h+c*k < 2^V) (h : a*X + b*Y + c*Z = a*U + b*T + c*L)
    (w : ℕ → ℕ → ℝ) :
    (a:ℝ) * (Phi (n+1) w f - Phi (n+1) w q) +
      (c:ℝ) * (Phi (n+1) w p - Phi (n+1) w s) =
      (b:ℝ) * (Phi (n+1) w r - Phi (n+1) w g) :=
  have he := packSum_injective V ((n+1)*(n+1)*(n+1))
    (fun i => a*f i + b*g i + c*p i) (fun i => a*q i + b*r i + c*s i)
    (fun i hi => (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (hx.2 i hi)) (Nat.mul_le_mul_left _ (hy.2 i hi)))
      (Nat.mul_le_mul_left _ (hz.2 i hi))).trans_lt hb)
    (fun i hi => (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (hu.2 i hi)) (Nat.mul_le_mul_left _ (ht.2 i hi)))
      (Nat.mul_le_mul_left _ (hl.2 i hi))).trans_lt hb)
    (by simpa only [packSum_add,packSum_mul,←hx.1,←hy.1,←hz.1,←hu.1,←ht.1,←hl.1] using h)
  have hΦ := Phi_congr (n+1) w he
  by simp only [Phi_add,Phi_smul] at hΦ; linarith only [hΦ]

theorem data_eval (P : Params) (X : ℕ) (x y z : ℝ) :
    Phi (P.n+1) (hwω P.n (fun _ => 1) (xyz x y z)) (slot P.V X) -
      Phi (P.n+1) (hwω P.n (fun _ => 1) (xyz x y z)) (fun _ => 2^(P.aH-1)) =
      pEval P X x y z := by
  simpa only [pEval,hw,one_pow,one_mul,xyz,ite_true,ite_false,show ¬(1:ℕ) = 0 by decide,
    show ¬(2:ℕ) = 0 by decide,show ¬(2:ℕ) = 1 by decide,mul_assoc] using!
      Phi_data P X (fun _ => 1) (xyz x y z)

theorem move {P : Params} {X Y Z A B C h l : ℕ} {i j k : Index}
    (ok : accepts P (source P h) (window P l i j k) X Y Z A B C = true)
    (x y z : ℝ) :
    (A:ℝ) * pEval P X x y z + (C:ℝ) *
      ((1000:ℝ)^(3*P.n) * pEval (source P l) Z (ForceBern.arg (span i) x)
        (ForceBern.arg (span j) y) (ForceBern.arg (span k) z)) =
      (B:ℝ) * pEval (source P h) Y x y z :=
  have hdata := agreed ok
  let ⟨a,b⟩ := data_rep P X hdata.pos hdata.xs
  let ⟨c,d⟩ := data_rep (source P h) Y hdata.pos hdata.ys
  let ⟨_,_,e,f,eq⟩ := desc_stage3 (window P l i j k) Z hdata.pos rfl rfl rfl hdata.zs hdata.room
  have r := sum3_eq a d e b c f hdata.budget hdata.word (hwω P.n (fun _ => 1) (xyz x y z))
  have ht :
      (1000:ℝ)^(3*P.n) * pEval (source P l) Z (ForceBern.arg (span i) x)
        (ForceBern.arg (span j) y) (ForceBern.arg (span k) z) =
      (1000:ℝ)^(3*P.n) * pEval (window P l i j k) Z (ForceBern.arg (span i) x)
        (ForceBern.arg (span j) y) (ForceBern.arg (span k) z) := rfl
  by
    rw [ht, ← arg_eq, ← arg_eq, ← arg_eq,← data_eval P X x y z,← data_eval (source P h) Y x y z]
    have ee := eq x y z
    simp only [window] at ee
    simp only [window]
    rw [← ee]
    exact r

end T22.ForcePlain.Move
