import T22.PriceBundle

/-! Each local row is an increasing map from the first d natural
numbers onto the neighbors of a vertex. Its bit mask represents the
actual star in the same order used for the packed comparisons. -/
noncomputable section
namespace T22.Price.Stripe
open CAP CAP.Enum Finset Rank Rank.Labels Replay

structure Row where
  d : ℕ
  atIndex : ℕ → Label

def unpack (s : ℕ) (v : Label) : Row :=
  let z := slot 64 s v.val
  ⟨slot 5 z 10,fun j => vertex (slot 5 z j)⟩

structure Matches (q : ℕ) (v : Label) (r : Row) : Prop where
  size : r.d ≤ 10
  count : r.d = degree q v
  sorted : ∀ i j, i < j → j < r.d → r.atIndex i < r.atIndex j
  edge : ∀ j < r.d, Labels.edge q v (r.atIndex j) = true

def verify (q : ℕ) (v : Label) (r : Row) : Bool :=
  Nat.ble r.d 10 && Nat.beq r.d (degree q v) &&
    allBelow (fun j => edge q v (r.atIndex j) &&
      allBelow (fun i => Nat.blt (r.atIndex i).val (r.atIndex j).val) j) r.d

variable {q : ℕ} {v : Label} {r : Row} {s : Finset Label}

theorem verify_ok (h : verify q v r = true) : Matches q v r :=
  let ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hd,he⟩ := Bool.and_eq_true_iff.mp h₁
  ⟨Nat.ble_eq.mp hd,Nat.beq_eq.mp he,fun i j h₁ h₂' =>
    Nat.blt_eq.mp ((allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp
      ((allBelow_iff _ _).mp h₂ j h₂')).2 i h₁),
    fun j hj => (Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp h₂ j hj)).1⟩

theorem Matches.inj (h : Matches q v r) : Set.InjOn r.atIndex (range r.d) :=
  fun i hi j hj e => (lt_trichotomy i j).elim
    (fun l => ((h.sorted _ _ l (mem_range.mp hj)).ne e).elim)
    (fun p => p.elim id (fun l => ((h.sorted _ _ l (mem_range.mp hi)).ne e.symm).elim))

theorem Matches.image (h : Matches q v r) :
    (range r.d).image r.atIndex = neighbors q v :=
  eq_of_subset_of_card_le
    (fun _ a => let ⟨i,hi,e⟩ := mem_image.mp a
                e ▸ (neighbor q v _).mpr (h.edge i (mem_range.mp hi)))
    ((degree_card q v).trans_le (h.count.symm.trans_le
      ((card_range r.d).symm.trans_le (card_image_iff.mpr h.inj).ge)))

theorem Matches.sum (h : Matches q v r) (f : Label → ℤ) :
    (∑ j ∈ range r.d, f (r.atIndex j)) = ∑ i ∈ neighbors q v, f i :=
  (sum_image h.inj).symm.trans (sum_congr h.image fun _ _ => rfl)

def maskOf (r : Row) (s : Finset Label) :=
  (BitVec.ofBoolListLE ((List.range r.d).map fun j => decide (r.atIndex j ∈ s))).toNat

theorem mask_lt (r : Row) (s : Finset Label) : maskOf r s < 2^r.d :=
  by simpa only [maskOf,List.length_map,List.length_range] using
    (BitVec.ofBoolListLE ((List.range r.d).map fun j => decide (r.atIndex j ∈ s))).isLt

theorem marked_eq {j : ℕ} (h : j < r.d) :
    (maskOf r s).testBit j = decide (r.atIndex j ∈ s) := by
  have he : j < (List.range r.d).length := by simpa using h
  simp only [maskOf,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_eq_getElem he,List.getElem_range,Option.map_some,Option.getD_some]


theorem selected (m : Matches q v r) (h : Star.allowed q v s) (f : Label → ℤ) :
    ∑ j ∈ range r.d, f (r.atIndex j) * (bit (maskOf r s) j : ℤ) = ∑ i ∈ s, f i :=
  calc
    _ = ∑ j ∈ range r.d, if r.atIndex j ∈ s then f (r.atIndex j) else 0 :=
      sum_congr rfl fun _ hj => by
        simp only [bit,marked_eq (mem_range.mp hj)]
        split <;> simp_all
    _ = ∑ i ∈ neighbors q v, if i ∈ s then f i else 0 :=
      m.sum (fun i => if i ∈ s then f i else 0)
    _ = _ := by rw [← sum_filter]; exact sum_congr (Finset.ext fun _ => mem_filter.trans ⟨And.right,fun hi => ⟨h.1 hi,hi⟩⟩) fun _ _ => rfl

theorem hits_eq (m : Matches q v r) (h : Star.allowed q v s) :
    hits r.d (maskOf r s) = s.card :=
  have he := selected m h (fun _ => 1)
  by simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at he
     simp only [hits,Packed.Fast.addUp_eq]
     exact_mod_cast he

theorem rejected (m : Matches q v r) (h : Star.allowed q v s) :
    notAllowed r.d (maskOf r s) = 0 :=
  have he := (Bool.and_eq_true_iff.mp (legal_marked h)).1
  by rw [notAllowed,hits_eq m h,m.count,← marked_len h,he]; rfl

theorem penalty (m : Matches q v r) (h : Star.allowed q v s) :
    special r.d (maskOf r s) = Star.extreme q v s := by
  rw [special, hits_eq m h, m.count,Star.extreme]
  simp [Bool.toNat, Nat.beq_eq]

end T22.Price.Stripe
