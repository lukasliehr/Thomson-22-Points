import T22.PriceKernel

/-! Enumeration of the legal insertions at a single vertex. The loop
never needs a list of global assignments to all sixty mesh edges. -/
noncomputable section
namespace T22.Price.Replay
open Finset Rank Rank.Labels CAP CAP.Enum

abbrev Flag := Label → Bool

def neighborhood (q : ℕ) (v : Label) :=
  (List.finRange 22).filter fun i => edge q v i

theorem nodup (q : ℕ) (v : Label) : (neighborhood q v).Nodup :=
  List.Nodup.filter _ (List.nodup_finRange _)

theorem mem {q : ℕ} {i v : Label} :
    i ∈ neighborhood q v ↔ edge q v i = true := by simp [neighborhood]

def marked (l : List Label) (w : Flag) := l.filter w

def extreme' (d r : ℕ) :=
  let c := Nat.sub d r
  if Nat.beq c 4 || Nat.beq c 7 then (1 : ℤ) else 0

def paid (p : Record) (w : Flag) (i j : Label) : ℤ :=
  if Nat.blt i.val j.val && (w i || w j) then p.loss i j else 0

def bill (p : Record) (d : ℕ) (v : Label) (l : List Label) (w : Flag) : ℤ :=
  let s := marked l w
  let u := ((s.map (p.arc v)).sum)
  let b := (l.map fun i => (l.map (paid p w i)).sum).sum
  u + b + p.A * extreme' d s.length + (p.C-p.B)*s.length

def goodSize (d r : ℕ) : Bool :=
  let b := Nat.sub d r
  Nat.ble 4 b && Nat.ble b 7 && Nat.ble r b &&
    (!Nat.beq b 7 || Nat.ble r 1) && (!Nat.beq b 6 || Nat.ble r 3)

def legal (q d : ℕ) (s : List Label) : Bool :=
  goodSize d s.length &&
    allList (fun i => !Nat.beq (degree q i) 4 && allList (fun j => !edge q i j) s) s

def starTest (p : Record) (q : ℕ) (v : Label) (l : List Label) (w : Flag) :=
  !(legal q (degree q v) (marked l w)) || decide (p.minStar v ≤ bill p (degree q v) v l w)

def walk (g : Flag → Bool) : List Label → Flag → Bool
  | [], w => g w
  | i :: l, w => walk g l w && walk g l (fun j => Nat.beq j.val i.val || w j)

def checkStar (p : Record) (q : ℕ) (v : Label) :=
  let l := neighborhood q v
  walk (starTest p q v l) l (fun _ => false)

def flags (s : Finset Label) (i : Label) := decide (i ∈ s)

theorem walk_sound (g : Flag → Bool) (s : Finset Label) : ∀ l w, walk g l w = true →
    (∀ i, w i = true → i ∈ s) → (∀ i ∈ s, i ∉ l → w i = true) → g (flags s) = true
  | [], w, h, hw, hs =>
      have e : w = flags s := funext fun i => Bool.eq_iff_iff.mpr
        ((Iff.intro (hw i) (fun a => hs i a (List.not_mem_nil))).trans decide_eq_true_iff.symm)
      (congrArg g e.symm).trans h
  | j::l, w, h, hw, hs =>
      let ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      if hj : j ∈ s then
        walk_sound g s l _ h₂
          (fun i hi => (Bool.or_eq_true _ _ |>.mp hi).elim
            (fun he => (Fin.ext (Nat.eq_of_beq_eq_true he)).symm ▸ hj) (hw i))
          (fun i hi he => Bool.or_eq_true _ _ |>.mpr
            (if a : i = j then Or.inl (Nat.beq_eq.mpr (congrArg Fin.val a))
             else Or.inr (hs i hi (fun m => (List.mem_cons.mp m).elim a he))))
      else walk_sound g s l w h₁ hw fun i hi he =>
        hs i hi fun m => (List.mem_cons.mp m).elim (fun a => hj (a ▸ hi)) he


variable {q : ℕ} {v : Label} {s : Finset Label}

theorem set_eq (q : ℕ) (v : Label) :
    (neighborhood q v).toFinset = Rank.neighbors q v :=
  Finset.ext fun _ => List.mem_toFinset.trans (mem.trans (neighbor _ _ _).symm)

theorem mark_eq (h : Star.allowed q v s) :
    (marked (neighborhood q v) (flags s)).toFinset = s :=
  Finset.ext fun _ => List.mem_toFinset.trans <|
    List.mem_filter.trans ⟨fun p => of_decide_eq_true p.2,
      fun hj => ⟨mem.mpr ((neighbor _ _ _).mp (h.1 hj)), decide_eq_true hj⟩⟩

theorem marked_len (h : Star.allowed q v s) :
    (marked (neighborhood q v) (flags s)).length = s.card :=
  (List.toFinset_card_of_nodup ((nodup q v).filter (flags s))).symm.trans
    (congrArg Finset.card (mark_eq h))

theorem legal_marked (h : Star.allowed q v s) :
    legal q (degree q v) (marked (neighborhood q v) (flags s)) = true :=
  let l := marked (neighborhood q v) (flags s)
  have hk (j) (hj : j ∈ l) : j ∈ s :=
    (mark_eq h) ▸ List.mem_toFinset.mpr hj
  have ht : goodSize (degree q v) l.length = true :=
    by simp only [l,marked_len h,goodSize, Nat.sub_eq,Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Nat.beq_eq,Nat.ble_eq]
       exact
         let ⟨_,_,a,b,c,d,e,_⟩ := h
         ⟨⟨⟨⟨a,b⟩,c⟩,or_iff_not_imp_left.mpr (fun hn => d (not_not.mp hn))⟩,
           or_iff_not_imp_left.mpr (fun hn => e (not_not.mp hn))⟩
  Bool.and_eq_true_iff.mpr ⟨ht,(allList_iff _ _).mpr fun i hi =>
    Bool.and_eq_true_iff.mpr ⟨(Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr fun e => h.2.1 i (hk i hi) (Nat.beq_eq.mp e)),
      (allList_iff _ _).mpr fun j hj =>
        (Bool.not_eq_true' _).mpr (h.2.2.2.2.2.2.2 i (hk i hi) j (hk j hj))⟩⟩


theorem arc_total (p : Record) (h : Star.allowed q v s) :
    ((marked (neighborhood q v) (flags s)).map (p.arc v)).sum = ∑ i ∈ s, p.arc v i :=
  (List.sum_toFinset _ ((nodup q v).filter (flags s))).symm.trans
    (sum_congr (mark_eq h) fun _ _ => rfl)

theorem pair_total (p : Record) (q : ℕ) (v : Label) (s : Finset Label) :
    ((neighborhood q v).map fun i => ((neighborhood q v).map (paid p (flags s) i)).sum).sum =
      p.sumLoss q v s :=
  have sum_over (f : Label → ℤ) :
      ((neighborhood q v).map f).sum = ∑ i ∈ Rank.neighbors q v, f i :=
    (List.sum_toFinset _ (nodup q v)).symm.trans (sum_congr (set_eq q v) fun _ _ => rfl)
  calc
    _ = ∑ i ∈ Rank.neighbors q v, ∑ j ∈ Rank.neighbors q v, paid p (flags s) i j :=
      (sum_over _).trans (sum_congr rfl fun i _ => sum_over _)
    _ = _ := by
      simp only [Rank.neighbors,sum_filter,Record.sumLoss,Rank.pairs]
      simp only [ite_sum_zero]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        simp only [paid,flags,touches,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.blt_eq,
          ← Fin.lt_def,ite_and]
        by_cases a : edge q v i = true <;> by_cases b : edge q v j = true <;> simp [a,b]


theorem bill_eq (p : Record) (h : Star.allowed q v s) :
    bill p (degree q v) v (neighborhood q v) (flags s) = p.localCost q v s := by
  simp only [bill,arc_total p h,pair_total,Record.localCost,marked_len h,extreme',Star.extreme,
    Bool.or_eq_true,Nat.beq_eq,Nat.sub_eq, Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem checkStar_sound {p : Record} (hc : checkStar p q v = true) (h : Star.allowed q v s) :
    p.minStar v ≤ p.localCost q v s :=
  have e := walk_sound (starTest p q v (neighborhood q v)) s _ _ hc
    (fun _ he => False.elim (Bool.false_ne_true he))
    (fun i hi he => False.elim (he (mem.mpr ((neighbor _ _ _).mp (h.1 hi)))))
  by simpa only [starTest,legal_marked h, Bool.not_true,Bool.false_or,bill_eq p h,
    decide_eq_true_eq] using e

end T22.Price.Replay
