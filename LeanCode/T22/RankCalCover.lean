import T22.RankCalBases
import T22.RankCalApproved
import T22.PriceCalBounds

/-! Relate the checked degree-19 rows to the same product interval
and to the actual vertex labels at which the price is applied. -/
noncomputable section
namespace T22.Price.Cal
open Rank Finset
open T22.Price.Lanes (left right cut)

theorem injective {u v : Scalar.Kind} (hu : u.valid) (hv : v.valid) (hk : u.key = v.key) :
    u = v := by
  rcases u with ⟨a,i,j,c⟩
  rcases v with ⟨b,m,n,e⟩
  simp only [Scalar.Kind.valid,Scalar.Kind.key] at hu hv hk
  have ab : a = b := by omega
  have im : i = m := by omega
  have jn : j = n := by omega
  have ce : c = e := by omega
  rw [ab, im, jn, ce]

theorem widths {k d : ℕ} (h : Approved (getItem k d)) (hp : present k d = true) :
    Good (basis d) (extra k d) :=
  have hd := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp hp).2
  have ht := accurate (d := d) (hd ▸ h.short)
  ⟨ht.base,ht.coeff,h.width⟩

theorem contained {z : TypeKey} {r t : ℝ}
    (h : Accurate z.index) (hz : z.admissible) (ht : t ∈ Set.Icc z.lower z.upper)
    (hr : 0 < r) (he : r^2 = 2-2*t) :
    Lanes.inBox (basis z.index) r := by
  simpa only [Lanes.inBox,Lanes.cut,Lanes.lo,Lanes.hi,h.lo,h.hi] using!
    Lanes.inside hz ht hr he

section
variable {u : Item} (a : Approved u) (h : Accurate u.d)

def stationary (u : Item) (s : Segment) (j : J) : ℝ :=
  1024 * (Core.numerator u.poly (left (basis u.d) s) (right (basis u.d) s) j:ℝ) / u.poly.d

theorem denom (a : Approved u) : 0 < (u.poly.d:ℝ) :=
  Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp a.interp).1)

set_option maxHeartbeats 1500000 in
theorem stationary_sum {r x y : ℝ} (a : Approved u) (s : Segment)
    (hs : x+y = 1) (hr : left (basis u.d) s*x + right (basis u.d) s*y = Core.grid*r) :
    ∑ j : J, (Core.wt x y j / Core.common) * stationary u s j =
        r * Direct.amount u.v (1-r^2/2) := by
  let f := Core.numerator u.poly (left (basis u.d) s) (right (basis u.d) s)
  have ht : Core.ev x y f = (Core.grid:ℝ)^19 * r * (u.poly.d*Direct.amount u.v (1-r^2/2)) :=
    Core.ev_numExtra a.interp hs hr
  have hd := denom a
  have hu : 0 < (Core.grid:ℝ) := by norm_num [Core.grid,Basis.grid]
  calc
    _ = 1024 * Core.ev x y f / Core.common / u.poly.d := by
      simp only [stationary,Core.ev,f,mul_sum,sum_div]
      exact sum_congr rfl (fun i _ => by ring)
    _ = _ := by
      rw [ht]
      simp only [Core.common,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
      field_simp

theorem stationary_low (a : Approved u) (h : Accurate u.d) (s : Segment) (j : J) :
    (extraVal u.u (row s j):ℝ) *
      Core.den (left (basis u.d) s) (right (basis u.d) s) j ≤ 2^40 * stationary u s j := by
  have hp := Int.cast_le (R := ℝ) |>.mpr (Coeff.checked h.narrow a.checked s j)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat] at hp
  simp only [stationary,Core.den,Core.mix,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [← mul_div_assoc,le_div_iff₀ (denom a)]
  linarith only [hp]

def table (a : Approved u) (h : Accurate u.d) (s : Segment) {r x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = 1)
    (hr : left (basis u.d) s*x + right (basis u.d) s*y = Core.grid*r) :
    Table u.v r (Core.p' (basis u.d) s) (Core.q' (basis u.d) s)
      (fun j => extraVal u.u (row s j)) where
  w j := Core.wt x y j / Core.common
  d j := Core.den (left (basis u.d) s) (right (basis u.d) s) j
  b j := Core.num (left (basis u.d) s) (right (basis u.d) s) 0 j
  c j i := Core.num (left (basis u.d) s) (right (basis u.d) s) (i.val+1) j
  a j := stationary u s j
  w_nonneg j := div_nonneg (mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)) Core.common_pos.le
  d_pos j := by exact_mod_cast Core.den_pos h.good s j
  den := Core.combine _ (Core.ev_den hs hr)
  base := Core.combine _ ((Core.ev_base hs (left (basis u.d) s)
      (right (basis u.d) s)).trans (mul_one _).symm)
  num i := Core.combine _ (Core.ev_num hs hr i)
  extra := stationary_sum a s hs hr
  base_lo j := by exact_mod_cast Core.base_low h.good s j
  lo j i := by exact_mod_cast (Core.bounds h.good s j i).1
  hi j i := by exact_mod_cast (Core.bounds h.good s j i).2
  extra_lo j := stationary_low a h s j

theorem exists_table (a : Approved u) {r : ℝ}
    (hr : Lanes.inBox (basis u.d) r) :
    ∃ s, Nonempty (Table u.v r (fun j i => val ((basis u.d).p i) (row s j))
      (fun j => val (basis u.d).q (row s j)) (fun j => extraVal u.u (row s j))) :=
  let ⟨i,hi,hl,hu⟩ := Lanes.locate _ _ hr.1 31 hr.2
  let ⟨_x,_y,hx,hy,hs,hv⟩ := Lanes.barycentric hl hu
  let s : Segment := ⟨i,Nat.lt_succ_of_le hi⟩
  ⟨s,⟨table a (accurate a.short) s hx hy hs hv⟩⟩

end

theorem covered {v : Scalar.Kind} {z : TypeKey} {r t : ℝ}
    (a : Approved (getItem v.key z.index)) (hv : v.valid) (hz : z.admissible)
    (hp : present v.key z.index = true) (ht : t ∈ Set.Icc z.lower z.upper)
    (hr : 0 < r) (he : r^2 = 2-2*t) :
    ∃ s, Nonempty (Table v r (fun j i => val ((basis z.index).p i) (row s j))
      (fun j => val (basis z.index).q (row s j)) (fun j => extraVal (extra v.key z.index) (row s j))) :=
  have hv' := injective a.valid hv (Nat.beq_eq.mp (Bool.and_eq_true_iff.mp hp).1)
  have hd := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp hp).2
  have hc := contained (accurate (d := z.index) (hd ▸ a.short)) hz ht hr he
  by simpa only [extra,hv',hd] using! exists_table a (by rw [hd]; exact hc)

theorem completed (h : ∀ n, Approved (findItem n)) : Bank :=
  ⟨fun {_ _} hp => widths (h _) hp,fun {_ _ _ _} hv hz hp ht hr he =>
    covered (h _) hv hz hp ht hr he⟩

end T22.Price.Cal
