import T22.PriceSmall
import T22.BillCalSound
import T22.RefStars

/-! Use the faster star convolution in both the direct split branch
and the calibrated branch without touching any previously checked row. -/
noncomputable section
namespace T22.Price.Fresh
open CAP CAP.Enum Census Replay Chunk

def first (q : ℕ) (p : Payload) (w : ℕ) :=
  Nat.blt q (Nat.shiftLeft 1 234) && Speed.total p &&
    RefStars.stars q p w && Simple.allOK q p

def later (q : ℕ) (p : Payload) (w : ℕ) :=
  Nat.blt q (Nat.shiftLeft 1 234) && Cal.Light.total p &&
    RefStars.stars q p w && Cal.Light.allOK q p

def directRow (e : Entry) := frcN (split.row e.1) fun g => first g e.2.2 e.2.1
def laterRow (e : Entry) := frcN (weak.row e.1) fun g => later g e.2.2 e.2.1

def direct (a b : ℕ) (xs : List Entry) :=
  Nat.beq (ids a xs) ((Dispatch.smallMask >>> a) &&& CAP.mask (b-a)) &&
    allList (fun e => Nat.ble a e.1 && directRow e) xs

def follow (a b : ℕ) (xs : List Entry) :=
  Nat.beq (ids a xs) (Cal.Batch.requested a b) &&
    allList (fun e => Nat.ble a e.1 && laterRow e) xs

theorem replace {q w : ℕ} {p : Payload} {x y : Bool}
    (h : (Nat.blt q (Nat.shiftLeft 1 234) && x && RefStars.stars q p w && y) = true) :
    (Nat.blt q (Nat.shiftLeft 1 234) && x && Speed.stars q p w && y) = true :=
  let ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  let ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  have hg := (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp c).1).trans_eq (Nat.one_shiftLeft _)
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨c,RefStars.sound hg d⟩,b⟩

theorem transfer {x y : Entry → Bool} {xs : List Entry} {a : ℕ}
    (h : allList (fun e => Nat.ble a e.1 && x e) xs = true)
    (f : ∀ e, x e = true → y e = true) :
    allList (fun e => Nat.ble a e.1 && y e) xs = true :=
  (allList_iff _ _).mpr fun e he =>
    let ⟨u,v⟩ := Bool.and_eq_true_iff.mp ((allList_iff _ _).mp h e he)
    Bool.and_eq_true_iff.mpr ⟨u,f e v⟩

variable {a b : ℕ} {xs : List Entry}

theorem paid (h : direct a b xs = true) : Small.Window a b :=
  let ⟨ids,rows⟩ := Bool.and_eq_true_iff.mp h
  Small.checked (xs := xs) (Bool.and_eq_true_iff.mpr ⟨ids,
    transfer rows (fun e h => replace (q := split.row e.1) (p := e.2.2)
      (w := e.2.1) (x := Speed.total e.2.2) (y := Simple.allOK (split.row e.1) e.2.2) h)⟩)

theorem calibrated (h : follow a b xs = true) : Cal.Batch.Window a b :=
  let ⟨ids,rows⟩ := Bool.and_eq_true_iff.mp h
  Cal.Light.done_subset (xs := xs) (Bool.and_eq_true_iff.mpr ⟨ids,
    transfer rows (fun e h => replace (q := weak.row e.1) (p := e.2.2)
      (w := e.2.1) (x := Cal.Light.total e.2.2)
      (y := Cal.Light.allOK (weak.row e.1) e.2.2) h)⟩)

end T22.Price.Fresh
#print axioms T22.Price.Fresh.paid
#print axioms T22.Price.Fresh.calibrated
