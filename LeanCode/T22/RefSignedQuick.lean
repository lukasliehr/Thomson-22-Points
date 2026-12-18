import T22.RefStrongFold

/-! The unweighted monomial contractions have a common denominator.
Perform the integer shifts and the absolute-value sum directly, avoiding
a least-common-multiple calculation at each arithmetic node. -/
noncomputable section
namespace T22.Labelled.Seal.Quick
open T22.Labelled.Kronecker Entry

def stride (a : Fin 3) : ℕ := if a.val=0 then 480 else if a.val=1 then 17760 else 21600

theorem point (a : Fin 3) : CAP.Wsos.kpt triLayout a = 2^(stride a) :=
  by fin_cases a <;> rfl

def sumN (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + f i)

theorem plus_same {D : ℕ} (hd : 0 < D) (a b c d : ℕ) (x y : ℤ) :
    Entry.plus ⟨D,a,b,x⟩ ⟨D,c,d,y⟩ = ⟨D,max a c,b+d,x+y⟩ :=
  by simp [Entry.plus,Nat.div_self hd]

theorem total_nonempty {f : ℕ → Entry} {B : ℕ → ℕ} {N : ℕ → ℤ} {D s : ℕ}
    (hd : 0 < D) (h : ∀ i, f i = ⟨D,s+i,B i,N i⟩) :
    ∀ n, Entry.total f (n+1) = ⟨D,s+n,sumN B (n+1),Digits.total N (n+1)⟩
  | 0 => by
    change (integer 0).plus (f 0) = _
    simp [h,Entry.plus,Entry.integer,sumN,Digits.total,Nat.div_self hd]
  | n+1 =>
    have e : Entry.total f (n+1+1) = (Entry.total f (n+1)).plus (f (n+1)) := rfl
    by rw [e,total_nonempty hd h n,h,plus_same hd,max_eq_right (by omega)]
       rfl

def bil (g : Case) (i j h : Label) (k : ℕ) (x y : Fin 3) : Entry :=
  let n := g.degree + 1 - k
  let num := Digits.total (fun d => Digits.total (fun e =>
    (g.gramTerm i j h k d e) * 2^(d*stride x + e*stride y)) n) n
  let bound := sumN (fun d => sumN (fun e => (g.gramTerm i j h k d e).natAbs) n) n
  ⟨4^34,2*(g.degree-k),bound,num⟩

theorem scalar (u : ℤ) (d e : ℕ) (x y : Fin 3) :
    ((rat u (4^34)).times ((variableAt triLayout x).power d)).times
      ((variableAt triLayout y).power e) =
    ⟨4^34,d+e,u.natAbs,u * 2^(d*stride x + e*stride y)⟩ :=
  by simp only [rat,times,power,variableAt,point,one_pow,mul_one,one_mul,zero_add,
     ← pow_mul,pow_add,mul_assoc,Nat.mul_comm d (stride x),Nat.mul_comm e (stride y)]

theorem evaluate {f : ℕ → ℕ → ℤ} (n : ℕ) (x y : Fin 3) :
    Entry.total (fun d => Entry.total (fun e => ((rat (f d e) (4^34)).times
      ((variableAt triLayout x).power d)).times ((variableAt triLayout y).power e)) (n+1)) (n+1) =
    ⟨4^34,2*n,sumN (fun d => sumN (fun e => (f d e).natAbs) (n+1)) (n+1),
      Digits.total (fun d => Digits.total (fun e => f d e * 2^(d*stride x + e*stride y)) (n+1)) (n+1)⟩ :=
  have hd : 0 < (4:ℕ)^34 := by decide
  have e (d) := total_nonempty (f := fun e => ((rat (f d e) (4^34)).times
      ((variableAt triLayout x).power d)).times ((variableAt triLayout y).power e))
      hd (fun e => scalar (f d e) d e x y) n
  by rw [two_mul]
     exact total_nonempty (s := n) hd (fun d => by rw [e d,Nat.add_comm d n]) n

theorem bil_eq (g : Case) {i j h : Label} (hij : i ≠ j) (hih : i ≠ h)
    (k : ℕ) (hk : k ≤ g.degree) (x y : Fin 3) :
    g.bilinear i j h k (variableAt triLayout x) (variableAt triLayout y) = bil g i j h k x y :=
  by simpa only [Case.bilinear,Case.count,if_neg hij,if_neg hih,bil,Nat.succ_sub hk] using!
       evaluate (f := g.gramTerm i j h k) (g.degree-k) x y

end T22.Labelled.Seal.Quick
