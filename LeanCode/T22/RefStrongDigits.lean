import T22.RefCheck
import CAP.Wsos.Gram

/-! Read a balanced coefficient from a packed evaluation. The proof works
for every stride layout, including the univariate layout with one live axis.
Unused positions must be zero and do not contribute to the loss. -/
noncomputable section
namespace T22.Labelled.Digits
open T22.Labelled.Kronecker Finset MvPolynomial
open CAP.Wsos (Params Bd ev pos)
abbrev Mon := Fin 3 →₀ ℕ

def bias (w : ℕ) := 2^(w-1)
def packed (w n : ℕ) (a : ℤ) : ℕ :=
  ((a + ↑(bias w * CAP.ones w n)) % (2:ℤ)^(w*n)).toNat

def digit (w x i : ℕ) : ℤ := (CAP.slot w x i : ℤ) - bias w

def atSlot (P : Params) (G : CAP.Wsos.Poly) (i : ℕ) : ℤ :=
  ∑ m ∈ G.support with pos P m = i, coeff m G

theorem slot_sum {P : Params} (hs : Sound P) {G : CAP.Wsos.Poly}
    (hg : G.totalDegree ≤ P.D) (i : ℕ) (m : Mon)
    (hm : m ∈ G.support) (he : pos P m = i) {A : Type} [AddCommMonoid A] (f : Mon → A) :
    ∑ u ∈ G.support with pos P u = i, f u = f m :=
  Finset.sum_eq_single_of_mem m (mem_filter.mpr ⟨hm,he⟩)
    fun _u hu ne => False.elim (ne (CAP.Wsos.eq_of_pos_eq hs.layout
      (CAP.Wsos.degree_le hg (mem_filter.mp hu).1)
      (CAP.Wsos.degree_le hg hm) ((mem_filter.mp hu).2.trans he.symm)))

theorem in_range {P : Params} (hs : Sound P) {G : CAP.Wsos.Poly}
    (hg : G.totalDegree ≤ P.D) : ∀ m ∈ G.support, pos P m ∈ range P.slots :=
  fun m hm => mem_range.mpr (((CAP.Wsos.pos_le P hs.first hs.second m).trans
    (Nat.mul_le_mul_left _ (CAP.Wsos.degree_le hg hm))).trans_lt hs.size)

theorem value_eq {P : Params} (hs : Sound P) {G : CAP.Wsos.Poly}
    (hg : G.totalDegree ≤ P.D) :
    ∑ i ∈ range P.slots, atSlot P G i * 2^(P.W*i) = ev P G :=
  calc
    _ = ∑ i ∈ range P.slots, ∑ m ∈ G.support with pos P m = i,
          coeff m G * 2^(P.W * pos P m) :=
      sum_congr rfl fun i _ => by
        rw [atSlot,sum_mul]
        exact sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2]
    _ = ev P G := (sum_fiberwise_of_maps_to (in_range hs hg) _).trans (CAP.Wsos.ev_eq _ _).symm

theorem repack {w n : ℕ} (hw : 1 ≤ w) (a : ℤ) (he : ↑(packed w n a) = a + ↑(bias w * CAP.ones w n)) :
    ∑ i ∈ range n, digit w (packed w n a) i * 2^(w*i) = a :=
  let p := packed w n a
  let m := (2:ℤ)^(w*n)
  have hm : 0 < m := by unfold m; positivity
  have hp : (p : ℤ) = (a + ↑(bias w * CAP.ones w n)) % m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')
  have hz : p < 2^(w*n) :=
    by exact_mod_cast (show (p:ℤ)<2^(w*n) from hp.trans_lt (Int.emod_lt_of_pos _ hm))
  have h₁ : ∑ i ∈ range n, (CAP.slot w (packed w n a) i : ℤ)*2^(w*i) = (p : ℤ) :=
    by simpa only [CAP.packSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using!
      congrArg (fun k : ℕ => (k : ℤ)) (CAP.packSum_slot w n p hz)
  have h₂ : ∑ i ∈ range n, (bias w : ℤ)*2^(w*i) = ↑(bias w * CAP.ones w n) :=
    by simp only [CAP.ones_eq w n hw,CAP.packSum,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,
      Nat.cast_ofNat,one_mul,← mul_sum]
  by simp only [digit,sub_mul,sum_sub_distrib,h₁,h₂]; exact (sub_eq_iff_eq_add).mpr he

theorem slot_bound {P : Params} (hs : Sound P) {G : CAP.Wsos.Poly} {B : ℕ}
    (hb : Bd G B P.D) (i : ℕ) : |atSlot P G i| ≤ (B : ℤ) :=
  if e : (G.support.filter fun m => pos P m = i).Nonempty then
    let ⟨m,hm⟩ := e
    have h := mem_filter.mp hm
    by rw [atSlot,slot_sum hs hb.totalDegree_le i m h.1 h.2]; exact hb.coeff_le _
  else by simp only [atSlot,not_nonempty_iff_eq_empty.mp e,sum_empty,abs_zero,Nat.cast_nonneg]

def limited (w n x i : ℕ) : ℤ := if i < n then digit w x i else 0

theorem digit_eq {n : ℕ} {P : Params} (hs : Sound P) {G : CAP.Wsos.Poly} {B : ℕ}
    (hb : Bd G B P.D) (hw : B < bias P.W) (hn : n ≤ P.slots)
    (he : ↑(packed P.W n (ev P G)) = ev P G + ↑(bias P.W * CAP.ones P.W n)) :
    ∀ i < P.slots, limited P.W n (packed P.W n (ev P G)) i = atSlot P G i :=
  let x := packed P.W n (ev P G)
  let d := fun i => limited P.W n x i - atSlot P G i
  have e : (2:ℕ)^P.W = bias P.W * 2 :=
    (congrArg (fun a => (2:ℕ)^a) (Nat.sub_add_cancel hs.width).symm).trans (pow_succ _ _)
  have hu (i : ℕ) (_ : i < P.slots) : |d i| < (2 : ℤ)^P.W :=
    have hf := (CAP.slot_lt P.W x i).trans_eq e
    have he : (2:ℤ)^P.W = (bias P.W : ℤ) * 2 := by exact_mod_cast e
    have hz := abs_le.mp (slot_bound hs hb i)
    by rw [he,abs_lt]; unfold d limited digit; split_ifs <;> omega
  have hc : ∑ i ∈ range P.slots, limited P.W n x i * 2^(P.W*i) = ev P G :=
    calc
      _ = ∑ i ∈ range n, limited P.W n x i * 2^(P.W*i) :=
        (sum_subset (range_mono hn) fun i _ hi => by simp [limited,mem_range.not.mp hi]).symm
      _ = _ := (sum_congr rfl fun i hi => by rw [limited,if_pos (mem_range.mp hi)]).trans (repack hs.width _ he)
  have hv : ∑ i ∈ range P.slots, d i * 2^(P.W*i) ≡ 0 [ZMOD (2:ℤ)^(P.W*P.slots)] :=
    by rw [show (∑ i ∈ range P.slots, d i * 2^(P.W*i)) = 0 by simp only [d,sub_mul,sum_sub_distrib,value_eq hs hb.totalDegree_le,hc,sub_self]]
  fun i hi => sub_eq_zero.mp (CAP.Wsos.digits_unique _ _ d hu hv i hi)

end T22.Labelled.Digits
