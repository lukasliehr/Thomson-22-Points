import T22.SplitSwitch

/-! Packed split checker adapted from Thomson17-Verify.T17.MapLayers and
the split and mask proofs. This version has 22 labels, 234 graph6 bits,
110-bit vertex-order witnesses and 22-bit link prefix masks. -/
noncomputable section
open CAP CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers

def commonArea (i n : Nat) :=
  let m := Nat.lor (Nat.shiftLeft 1 i) (Nat.shiftLeft 1 n)
  Nat.xor (mask 484) (Nat.lor (Nat.mul m (ones 22 22))
    (Nat.lor (Nat.shiftLeft 4194303 (Nat.mul 22 i)) (Nat.shiftLeft 4194303 (Nat.mul 22 n))))

def compare (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (t code : Nat) :=
  let y := route switches code (matrix t)
  let z := commonArea i.val n
  passes switches code &&
  Nat.beq (Nat.land (matrix q) z) (Nat.land y z) &&
  Nat.beq (slot 22 y i.val) (activeRow i n R s r) &&
  Nat.beq (slot 22 y n) (freshRow i R s r)

theorem route_perm (l : List Nat) (p x : ℕ) (h : passes l p = true) :
    ∃ f : Equiv.Perm Vertex, ∀ i j : Vertex,
      (route l p x).testBit (22*i.val+j.val) = x.testBit (22*(f i).val+(f j).val) := by
  induction l generalizing p x with
  | nil => exact ⟨Equiv.refl _,fun _ _ => rfl⟩
  | cons d l ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    have ok : StageOK d (Nat.land 2097151 p) :=
      ⟨lt_of_le_of_lt (show 2097151 &&& p ≤ 2097151 from Nat.and_le_left) (by decide),ha⟩
    obtain ⟨g,hg⟩ := ih _ (stage x d (Nat.land 2097151 p)) hb
    exact ⟨g.trans ok.perm,fun i j => (hg i j).trans (ok.transform _ _ _)⟩

theorem clear_row {i k : ℕ} (ne : i ≠ k) (j : Vertex) :
    (4194303 <<< (22*i)).testBit (22*k+j.val) = false := by
  rw [show 4194303 = 2^22 - 1 by decide,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases h : 22*k+j.val ≥ 22*i
  · simp only [decide_eq_false (show ¬ (22*k+j.val-22*i < 22) by omega), Bool.and_false]
  · rw [decide_eq_false h,Bool.false_and]

theorem common_bit {i n : ℕ} (hi : i < n) (hn : n < 22) {a b : Vertex}
    (ai : i ≠ a.val) (an : n ≠ a.val) (bi : i ≠ b.val) (bn : n ≠ b.val) :
    (commonArea i n).testBit (22*a.val+b.val) = true := by
  have l : ((1 <<< i) ||| (1 <<< n)) < 2^22 := by
    by_contra h
    obtain ⟨k,hk,t⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (le_of_not_gt h)
    rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow,
      Nat.testBit_two_pow] at t
    simp only [Bool.or_eq_true,decide_eq_true_eq] at t
    omega
  change (mask 484 ^^^ (((1 <<< i) ||| (1 <<< n))*ones 22 22 |||
      ((4194303 <<< (22*i)) ||| (4194303 <<< (22*n))))).testBit _ = true
  rw [mask_eq,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_or,Nat.testBit_or,
    clear_row ai,clear_row an,copies (by decide) a.isLt l b.isLt,
    Nat.testBit_or,Nat.one_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow,
    Nat.testBit_two_pow,decide_eq_false bi,decide_eq_false bn,
    decide_eq_true (show 22*a.val+b.val < 484 by omega)]
  rfl

variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : Nat} {t p : Nat}

theorem active_eq (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d) (j : Vertex) :
    (activeRow i n R s r).testBit j.val = newEdge q n i R s r i j := by
  have hz := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hz).2
  have hx := prefix_bit hp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hz).1).1
    (hd.trans hn) j
  change ((1 <<< n) ||| (pref R R.d ^^^ (pref R r ^^^ pref R (s+1)))).testBit _ = _
  rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_xor,
    Nat.testBit_xor,hx _ le_rfl,hx _ hr.le,hx _ (by omega)]
  have hj : edge q i j = Nat.blt (pos R j) R.d :=
    (ring_pos hc j).2.trans (congrArg (fun a => Nat.blt a R.d) (ring_pos hc j).1)
  by_cases he : j.val = n
  · simp [newEdge,hi.ne,he]
  have hn' := Ne.symm he
  by_cases e : j = i
  · subst j
    have k : Nat.blt (pos R i) R.d = false := by rw [← hj];simp [edge]
    have l := Nat.le_of_not_lt (show ¬pos R i < R.d by rw [←Nat.blt_eq,k];decide)
    simp [newEdge,hi.ne,hn',edge,k,show Nat.blt (pos R i) r = false by
      simp [Bool.eq_false_iff,Nat.blt_eq,show ¬pos R i < r by omega],
      show Nat.blt (pos R i) (s+1) = false by simp [Bool.eq_false_iff,Nat.blt_eq,show ¬pos R i < s+1 by omega]]
  simp [newEdge,hi.ne,he,hn',hj,show (j == i) = false by simp [e]]
  have f (a b : ℕ) : Nat.blt a b = decide (a < b) := by
    apply Bool.eq_iff_iff.mpr; rw [Nat.blt_eq,decide_eq_true_eq]
  simp only [f]
  by_cases h : pos R j ≤ s
  · rw [decide_eq_true (show pos R j < R.d by omega),decide_eq_true (show pos R j < r by omega),
      decide_eq_true (show pos R j < s+1 by omega),decide_eq_false (show ¬s < pos R j by omega)]
    rfl
  rw [decide_eq_false (show ¬pos R j < s+1 by omega),decide_eq_true (show s < pos R j by omega)]
  by_cases k : pos R j < r
  · rw [decide_eq_true k,decide_eq_true (show pos R j < R.d by omega)];rfl
  rw [decide_eq_false k];simp

theorem fresh_eq (hn : n < 22) (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d) (j : Vertex) :
    (freshRow i R s r).testBit j.val = newEdge q n i R s r (vertex n) j := by
  have hz := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hz).2
  have hx := prefix_bit hp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hz).1).1
    (hd.trans hn) j
  change ((1 <<< i.val) ||| (pref R (r+1) ^^^ pref R s)).testBit _ = _
  rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_xor,hx _ (by omega),
    hx _ (by omega),newEdge]
  have eq : ((pos R j).blt (r+1) ^^ (pos R j).blt s) =
      (s.ble (pos R j) && (pos R j).ble r) := by
    by_cases h : pos R j < s
    · rw [Nat.blt_eq.mpr h,Nat.blt_eq.mpr (show pos R j < r+1 by omega),
        Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (not_le.mpr h))]
      rfl
    · rw [Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp h),Nat.ble_eq.mpr (Nat.le_of_not_lt h)]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.xor_false,Bool.true_and,Nat.blt_eq,Nat.ble_eq];omega
  rw [eq,show (vertex n).val = n from Nat.mod_eq_of_lt hn]
  have he : decide (i.val = j.val) = (j == i) := Bool.eq_iff_iff.mpr
    (by rw [decide_eq_true_eq,Fin.val_inj,beq_iff_eq]; exact eq_comm)
  simp [he]

theorem compare_sound (hq : layout q = true) (ht : layout t = true)
    (hn : n < 22) (hi : i.val < n) (hc : cycles q n i R = true)
    (hp : prefixOK R = true) (hs : s+2 ≤ r) (hr : r < R.d)
    (h : compare q n i R s r t p = true) :
    ∃ f : Equiv.Perm Vertex, ∀ a b, newEdge q n i R s r a b = edge t (f a) (f b) := by
  unfold compare at h
  simp only [Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨valid,maskEq⟩,pivot⟩,new⟩ := h
  obtain ⟨f,eq⟩ := route_perm switches p (matrix t) valid
  have px (j) : newEdge q n i R s r i j = edge t (f i) (f j) := by
    rw [← active_eq hn hi hc hp hs hr,← pivot,slot_bit,eq,layout_bit ht]
  have nx (j) : newEdge q n i R s r (vertex n) j = edge t (f (vertex n)) (f j) := by
    have v : (vertex n).val = n := Nat.mod_eq_of_lt hn
    have y := eq (vertex n) j
    rw [v] at y
    rw [← fresh_eq hn hc hp hs hr,←new,general_slot_bit j.isLt,y,layout_bit ht]
  refine ⟨f,fun a b => ?_⟩
  by_cases ai : a = i
  · rw [ai]; exact px b
  by_cases an : a.val = n
  · have ae : a = vertex n := Fin.ext (by rw [← an];exact (Nat.mod_eq_of_lt a.isLt).symm)
    rw [ae]; exact nx b
  by_cases bi : b = i
  · rw [bi,newEdge_sym,edge_sym]; exact px a
  by_cases bn : b.val = n
  · have be : b = vertex n := Fin.ext (by rw [← bn];exact (Nat.mod_eq_of_lt b.isLt).symm)
    rw [be,newEdge_sym,edge_sym]; exact nx a
  have mm := congrArg (fun y : ℕ => y.testBit (22*a.val+b.val)) maskEq
  change ((matrix q) &&& commonArea i.val n).testBit (22*a.val+b.val) =
    ((route switches p (matrix t)) &&& commonArea i.val n).testBit (22*a.val+b.val) at mm
  rw [Nat.testBit_and,Nat.testBit_and,common_bit hi hn (mt Fin.ext (Ne.symm ai)) (Ne.symm an)
    (mt Fin.ext (Ne.symm bi)) (Ne.symm bn),Bool.and_true,Bool.and_true,
    layout_bit hq,eq,layout_bit ht] at mm
  simpa [newEdge,an,bn,show (a == i) = false by simp [ai],
    show (b == i) = false by simp [bi]] using mm


end T22.Split.Layers
