import T22.RefSixBase

noncomputable section
namespace T22.Six
open MvPolynomial

structure Entry where
  den : ℕ
  deg : ℕ
  bound : ℕ
  num : ℤ

namespace Entry

def rat (n : ℤ) (d : ℕ) : Entry := ⟨d,0,n.natAbs,n⟩
def integer (n : ℕ) : Entry := ⟨1,0,n,n⟩
def variableAt (P : Params) (x : Fin 6) : Entry := ⟨1,1,1,kpt P x⟩

def neg (a : Entry) : Entry := ⟨a.den,a.deg,a.bound,-a.num⟩

def plus (a b : Entry) : Entry :=
  let d := Nat.lcm a.den b.den
  let u := d/a.den
  let v := d/b.den
  ⟨d,max a.deg b.deg,u*a.bound + v*b.bound,(u:ℤ)*a.num + (v:ℤ)*b.num⟩

def minus (a b : Entry) : Entry := a.plus b.neg
def times (a b : Entry) : Entry :=
  ⟨a.den*b.den,a.deg+b.deg,a.bound*b.bound,a.num*b.num⟩
def power (a : Entry) (d : ℕ) : Entry := ⟨a.den^d,a.deg*d,a.bound^d,a.num^d⟩
def total (f : ℕ → Entry) : ℕ → Entry :=
  Nat.rec (motive := fun _ => Entry) (integer 0) (fun i acc => acc.plus (f i))

end Entry

def liftZ : IPoly →+* Poly := MvPolynomial.map (Int.castRingHom ℝ)

def Models (P : Params) (a : Entry) (p : Poly) : Prop :=
  0 < a.den ∧ ∃ F : IPoly,
    Bd F a.bound a.deg ∧ ev P F = a.num ∧ liftZ F = C (a.den : ℝ) * p

namespace Models
open Entry

variable {P : Params} {a b : Entry} {p q : Poly}

theorem congr (h : Models P a p) (e : p = q) : Models P a q := e ▸ h

theorem rat (n : ℤ) (d : ℕ) (hd : 0 < d) :
    Models P (Entry.rat n d) (C ((n:ℝ)/d)) :=
  ⟨hd, C n, Bd.C (Int.abs_eq_natAbs _).le, eval_C _,
   by simp only [liftZ,map_C,Int.coe_castRingHom,Entry.rat,← C_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne' : (d:ℝ) ≠ 0)]⟩

theorem integer (n : ℕ) : Models P (Entry.integer n) (n : Poly) :=
  ⟨Nat.zero_lt_one, C (n:ℤ), Bd.natCast n, eval_C _, by simp [liftZ,Entry.integer]⟩

theorem zero : Models P (Entry.integer 0) 0 := (integer 0).congr (by simp)
theorem one : Models P (Entry.integer 1) 1 := (integer 1).congr (by simp)
theorem two : Models P (Entry.integer 2) 2 := (integer 2).congr (by simp)

theorem variableAt (x : Fin 6) : Models P (Entry.variableAt P x) (X x) :=
  ⟨Nat.zero_lt_one,X x,Bd.X x, eval_X _, by simp [liftZ,Entry.variableAt]⟩

theorem neg (h : Models P a p) : Models P a.neg (-p) :=
  let ⟨hd,F,hb,he,hl⟩ := h
  ⟨hd,-F,hb.neg, by rw [map_neg,he]; rfl,
    by rw [map_neg,hl,mul_neg]; rfl⟩

theorem times (h : Models P a p) (g : Models P b q) : Models P (a.times b) (p*q) :=
  let ⟨hd,F,hb,he,hl⟩ := h
  let ⟨hd',G,hb',he',hl'⟩ := g
  ⟨Nat.mul_pos hd hd',F*G,hb.mul hb', by rw [map_mul,he,he']; rfl,
    by simp only [Entry.times,map_mul,hl,hl',Nat.cast_mul]; ring⟩

theorem power (h : Models P a p) (d : ℕ) : Models P (a.power d) (p^d) :=
  let ⟨hd,F,hb,he,hl⟩ := h
  ⟨pow_pos hd d,F^d,hb.pow d,by rw [map_pow,he]; rfl,
    by simp only [Entry.power, map_pow,hl,Nat.cast_pow,mul_pow]⟩

theorem lift_multiple {d k : ℕ} {F : IPoly}
    (h : liftZ F = C (d:ℝ) * p) (hdiv : d ∣ k) :
    liftZ (C (↑(k/d : ℕ) : ℤ) * F) = C (k:ℝ) * p :=
  have e : ((↑(k/d) : ℝ) * d) = k := by exact_mod_cast Nat.div_mul_cancel hdiv
  have hl : liftZ (C ((↑(k/d : ℕ)) : ℤ)) = C (↑(k/d : ℕ) : ℝ) := by simp only [liftZ,map_C,Int.coe_castRingHom,Int.cast_natCast]
  by rw [map_mul,h,hl,← mul_assoc,← C_mul,e]

theorem plus (h : Models P a p) (g : Models P b q) : Models P (a.plus b) (p+q) :=
  let ⟨hd,F,hb,he,hl⟩ := h
  let ⟨hd',G,hb',he',hl'⟩ := g
  let d := Nat.lcm a.den b.den
  let u := d/a.den
  let v := d/b.den
  ⟨Nat.lcm_pos hd hd', C (u:ℤ)*F+C (v:ℤ)*G,
   ((hb.smul u).mono le_rfl (le_max_left _ _)).add
     ((hb'.smul v).mono le_rfl (le_max_right _ _)),
    by simp only [map_add,map_mul,he,he',show ev P (C (u:ℤ)) = u from eval_C _,
        show ev P (C (v:ℤ)) = v from eval_C _]; rfl,
    by rw [map_add,lift_multiple hl (Nat.dvd_lcm_left a.den b.den),
        lift_multiple hl' (Nat.dvd_lcm_right a.den b.den),mul_add]; rfl⟩

theorem minus (h : Models P a p) (g : Models P b q) : Models P (a.minus b) (p-q) :=
  (h.plus g.neg).congr (sub_eq_add_neg _ _).symm

theorem total {f : ℕ → Entry} {q : ℕ → Poly} :
    ∀ n : ℕ, (∀ i < n, Models P (f i) (q i)) →
      Models P (Entry.total f n) (∑ i ∈ Finset.range n, q i)
  | 0, _ => zero.congr (Finset.sum_range_zero _).symm
  | n+1, h => ((total n (fun i hi => h i (Nat.lt_succ_of_lt hi))).plus
      (h n (Nat.lt_succ_self n))).congr (Finset.sum_range_succ _ _).symm

end Models

def Entry.sumF {n : ℕ} [NeZero n] (f : Fin n → Entry) : Entry :=
  Entry.total (fun i => f (Fin.ofNat n i)) n

theorem Models.sumF {P : Params} {n : ℕ} [NeZero n] {f : Fin n → Entry} {q : Fin n → Poly}
    (h : ∀ i, Models P (f i) (q i)) :
    Models P (Entry.sumF f) (∑ i, q i) :=
  have e := (Fin.sum_univ_eq_sum_range (fun i => q (Fin.ofNat n i)) n).symm
  (Models.total (q := fun i => q (Fin.ofNat n i)) n (fun i _ => h (Fin.ofNat n i))).congr
    (by simpa only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self] using e)

end T22.Six
