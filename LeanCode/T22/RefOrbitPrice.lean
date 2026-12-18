import T22.RefOrbitModel
import T22.RefSixRapid
import T22.FaceMarkedFloor

/-! Pointwise interface for the checked integer Kronecker entries.
The helper composes the existing polynomial bounds and only extracts
digits after the complete expression has been assembled. -/
noncomputable section
namespace T22.WeakOrbit
open Labelled Labelled.Kronecker Entry MvPolynomial Finset
open CAP.Wsos (Params)

def At (P : Params) (x : Vector3) (u : Entry) (a : ℝ) : Prop :=
  ∃ U : Poly, Models P u U ∧ eval x U = a

namespace At
variable {P : Params} {x : Vector3} {u v : Entry} {a b : ℝ}

theorem integer (n : ℕ) : At P x (Entry.integer n) n :=
  ⟨_,Models.integer n,eval_C _⟩

theorem zero : At P x (Entry.integer 0) 0 := ⟨_,Models.zero,map_zero _⟩
theorem one : At P x (Entry.integer 1) 1 := ⟨_,Models.one,map_one _⟩
theorem two : At P x (Entry.integer 2) 2 := ⟨_,Models.two,map_ofNat _ _⟩
theorem axis (i : Fin 3) : At P x (variableAt P i) (x i) :=
  ⟨_,Models.variableAt i,eval_X _⟩
theorem rat (n : ℤ) (d : ℕ) (h : 0 < d) : At P x (Entry.rat n d) ((n:ℝ)/d) :=
  ⟨_,Models.rat n d h,eval_C _⟩
theorem cong (h : At P x u a) (e : a = b) : At P x u b := e ▸ h
theorem plus (h : At P x u a) (g : At P x v b) : At P x (u.plus v) (a+b) :=
  let ⟨_,hu,e⟩ := h
  let ⟨_,hv,f⟩ := g
  ⟨_,hu.plus hv,by rw [map_add,e,f]⟩
theorem minus (h : At P x u a) (g : At P x v b) : At P x (u.minus v) (a-b) :=
  let ⟨_,hu,e⟩ := h
  let ⟨_,hv,f⟩ := g
  ⟨_,hu.minus hv,by rw [map_sub,e,f]⟩
theorem times (h : At P x u a) (g : At P x v b) : At P x (u.times v) (a*b) :=
  let ⟨_,hu,e⟩ := h
  let ⟨_,hv,f⟩ := g
  ⟨_,hu.times hv,by rw [map_mul,e,f]⟩
theorem neg (h : At P x u a) : At P x u.neg (-a) :=
  let ⟨_,hu,e⟩ := h
  ⟨_,hu.neg,by rw [map_neg,e]⟩
theorem power (h : At P x u a) (n : ℕ) : At P x (u.power n) (a^n) :=
  let ⟨_,hu,e⟩ := h
  ⟨_,hu.power n,by rw [map_pow,e]⟩

theorem total {f : ℕ → Entry} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ i, At P x (f i) (g i)) :
    At P x (Entry.total f n) (∑ i ∈ range n, g i) :=
  let q := fun i => (h i).choose
  have hv := fun i => (h i).choose_spec
  ⟨∑ i ∈ range n, q i, Models.total _ (fun i _ => (hv i).1),
    by rw [map_sum]; exact sum_congr rfl fun i _ => (hv i).2⟩

end At

def collect {α : Type} (l : List α) (f : α → Entry) : Entry :=
  l.foldr (fun v a => (f v).plus a) (integer 0)

theorem collect_at {α : Type} {P : Params} {x : Vector3} {f : α → Entry} {g : α → ℝ}
    (l : List α) (h : ∀ i ∈ l, At P x (f i) (g i)) :
    At P x (collect l f) (l.map g).sum := by
  induction l with
  | nil => exact At.zero
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    exact (h _ List.mem_cons_self).plus (ih fun a ha => h a (List.mem_cons_of_mem i ha))

def wage (z : ℤ) : ℝ := (z:ℝ)/2^48

def price (P : Params) (n : ℕ) (u : Entry) (z : ℤ) : Bool :=
  Digits.check P n u && Nat.blt (n*u.bound) (Digits.bias P.W - 1) &&
    decide (z*u.den ≤ (2:ℤ)^48 * Six.Digits.rapid P.W n u.num)

theorem rapid_eq {P : Params} {a : Entry} {F : Poly} (h : Models P a F) (hs : Sound P)
    {n : ℕ} (ok : Digits.check P n a = true) (hsmall : n*a.bound < Digits.bias P.W - 1) :
    Six.Digits.rapid P.W n a.num = Digits.score P.W n a.num :=
  let ⟨_hd,G,hb,he,_hl⟩ := h
  let ⟨h₁,hp⟩ := Bool.and_eq_true_iff.mp ok
  let ⟨h₂,hw⟩ := Bool.and_eq_true_iff.mp h₁
  let ⟨hn,hg⟩ := Bool.and_eq_true_iff.mp h₂
  have hg' := hb.mono le_rfl (Nat.ble_eq.mp hg)
  have h₃ : (Digits.packed P.W n (CAP.Wsos.ev P G) : ℤ) =
      CAP.Wsos.ev P G + ↑(Digits.bias P.W * CAP.ones P.W n) :=
    by rw [he]; exact eq_of_beq hp
  have e := Digits.digit_eq hs hg' (Nat.blt_eq.mp hw) (Nat.ble_eq.mp hn) h₃
  have u : ∀ i < n, |Six.Digits.digit P.W (Six.Digits.packed P.W n a.num) i| ≤ (a.bound:ℤ) :=
    fun i hi =>
      have eq := e i (hi.trans_le (Nat.ble_eq.mp hn))
      by rw [Digits.limited,if_pos hi,he] at eq
         change |Digits.digit P.W (Digits.packed P.W n a.num) i| ≤ _
         rw [eq]; exact Digits.slot_bound hs hg' i
  have hm := Six.Digits.mass_eq hs.width (Six.Digits.packed_lt _ _ _) (Nat.blt_eq.mp hw) hsmall u
  have ee : Digits.score P.W n a.num = Six.Digits.score P.W n a.num := rfl
  by
    rw [ee]
    by_cases b : n = 0
    · simp [b,Six.Digits.rapid,Six.Digits.score,Six.Digits.total_eq]
    · rw [Six.Digits.rapid,if_neg b,Six.Digits.score,Six.Digits.total_eq]
      simp only [hm,Six.Digits.split_lower,sum_sub_distrib,sum_ite_eq',mem_range,if_pos (Nat.pos_of_ne_zero b)]

theorem price_bound {P : Params} {x : Vector3} {u : Entry} {n : ℕ} {z : ℤ} {a : ℝ}
    (hs : Sound P) (hx : Cube x) (h : At P x u a)
    (hp : price P n u z = true) : wage z ≤ a :=
  let ⟨_,hu,e⟩ := h
  let ⟨h₀,he⟩ := Bool.and_eq_true_iff.mp hp
  let ⟨hc,hn⟩ := Bool.and_eq_true_iff.mp h₀
  have hb := Digits.bound hu hs hc hx
  have hv : (z:ℝ) * u.den ≤ 2^48 * (Six.Digits.rapid P.W n u.num : ℝ) :=
    by exact_mod_cast of_decide_eq_true he
  by
    rw [rapid_eq hu hs hc (Nat.blt_eq.mp hn)] at hv
    rw [e] at hb
    rw [wage,div_le_iff₀ (by norm_num)]
    exact (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hu.1 : (0:ℝ) < u.den)).mp
      (by linarith only [hv,hb])

end T22.WeakOrbit
