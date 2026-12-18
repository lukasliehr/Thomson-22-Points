import T22.RefStars
import T22.BillCalSound
import CAP.Core.PackedLinSound

/-! The price matrix has 23 consecutive 40-bit slots per column.
Extract this 920-bit block once. The inner loop then touches only the
strict upper triangle and uses the literal common-neighbor count for
the table of calibrated corrections. -/

noncomputable section
namespace T22.Price.RefCal
open CAP CAP.Enum Rank Rank.Labels Replay
open T22.Packed.Fast (force)
open Simple (width slot40)
open Cal
def field (M h : ℕ) := Nat.land (Nat.shiftRight M h) 1099511627775

def validKey (l r c : ℕ) (edge : Bool) :=
   Nat.ble l r && Nat.ble r 6 &&
    ((Bool.not edge && Nat.ble c (Nat.add l 4)) || (edge && Nat.beq c 2))

def formula (a b c d e f g u k r y weak : ℕ) (paid loss arc : ℕ) :=
  let p := Nat.add 18446744073709551616 (Nat.mul 9007199254740992 (Nat.add y weak))
  let n := Nat.add paid (Nat.shiftLeft (Nat.add (Nat.mul y loss) arc) 26)
  present k r && Light.accept a b c d e f g u (basis r) (extra k r) p n

def answer (p : Payload) (i j a b c d e f g u k x y n : ℕ) (edge : Bool) :=
  let v := Nat.add (Nat.mul 22 i) j
  let paid := slot 64 p.pairs v
  let loss := slot 28 p.losses v
  let run := formula a b c d e f g u k
  if edge then
    run 0 0 0 paid loss 0 && run 1 1 0 paid loss 0 && run 2 2 0 paid loss 0 &&
    (Nat.beq x 4 || Nat.beq y 4 ||
      run 3 0 2 paid loss (Nat.add (slot 28 p.arcs v) (slot 28 p.arcs (Nat.add (Nat.mul 22 j) i))))
  else
    let base := Nat.add 4 (Nat.div (Nat.mul n (Nat.add n 1)) 2)
    allBelow (fun h => frcN (Nat.add base h) fun z => run z h 0 paid loss 0) (Nat.add n 1)

def low (x y : ℕ) :=
  Bool.rec (motive := fun _ => ℕ) (Nat.sub y 4) (Nat.sub x 4) (Nat.blt x y)
def high (x y : ℕ) :=
  Bool.rec (motive := fun _ => ℕ) (Nat.sub x 4) (Nat.sub y 4) (Nat.blt x y)
def key (l r c : ℕ) (e : Bool) :=
  Nat.add (Nat.add (Nat.mul 1024 e.toNat) (Nat.mul 128 l)) (Nat.add (Nat.mul 16 r) c)

def evalCell (p : Payload) (i j a b c d e f g x y n : ℕ) (edge : Bool) : Bool :=
  let l := low x y
  let r := high x y
  validKey l r n edge &&
    (frcN (key l r n edge) fun k =>
     frcN (width a b c d e f g) fun u =>
     answer p i j a b c d e f g u k x y n edge)

def probe (q : ℕ) (p : Payload) (i j J y a b c d e f g : ℕ) :=
  let I := Direct.Wide.neigh q i
  let x := Direct.Fast.count I
  frcN (Direct.Fast.count (Nat.land I J)) fun n =>
    evalCell p i j a b c d e f g x y n (RefStars.connect q i j)

def narrow (q : ℕ) (p : Payload) (j J y a b c d e f g i : ℕ) :=
  let h := Nat.mul 40 i
  frcN (field a h) fun A => frcN (field b h) fun B =>
  frcN (field c h) fun C => frcN (field d h) fun D =>
  frcN (field e h) fun E => frcN (field f h) fun F =>
  frcN (field g h) fun G =>
    probe q p i j J y A B C D E F G

def colOp (q : ℕ) (p : Payload) (j a b c d e f g : ℕ) :=
  frcN (Direct.Wide.neigh q j) fun J => frcN (Direct.Fast.count J) fun y =>
  allBelow (narrow q p j J y a b c d e f g) j

def stripe (q : ℕ) (p : Payload) (a b c d e f g j : ℕ) :=
  frcN (slot 920 a j) fun A => frcN (slot 920 b j) fun B =>
  frcN (slot 920 c j) fun C => frcN (slot 920 d j) fun D =>
  frcN (slot 920 e j) fun E => frcN (slot 920 f j) fun F =>
  frcN (slot 920 g j) fun G => colOp q p j A B C D E F G

def allOK (q : ℕ) (p : Payload) :=
  let M := matrix p
  frcN (M 0) fun a => frcN (M 1) fun b => frcN (M 2) fun c =>
  frcN (M 3) fun d => frcN (M 4) fun e => frcN (M 5) fun f =>
  frcN (M 6) fun g => allBelow (stripe q p a b c d e f g) 22

def factor (p : Payload) (i j : Label) (a b c d e f g u k : ℕ) (t : TypeKey) :=
  let v := ij i j
  formula a b c d e f g u k t.index t.gone (if t.weak then 2 else 0)
    (slot 64 p.pairs v) (slot 28 p.losses v)
    (if t.weak then Nat.add (slot 28 p.arcs v) (slot 28 p.arcs (ij j i)) else 0)

theorem factor_eq (p : Payload) (i j : Label) (a b c d e f g u k : ℕ) :
    factor p i j a b c d e f g u k = Light.atKey p i j a b c d e f g u k := by
  funext z
  have eq (y : ℕ) : Nat.shiftLeft y 26 = Nat.mul 67108864 y :=
    (Nat.shiftLeft_eq _ _).trans (Nat.mul_comm _ _)
  simp only [factor,formula,Light.atKey,force,Quick.credit,Quick.debit,eq]

def via (f : TypeKey → Bool) (x y n : ℕ) (e : Bool) :=
  if e then
    allBelow (fun h => f ⟨true,2,h,false⟩) 3 &&
      (Nat.beq x 4 || Nat.beq y 4 || f ⟨true,2,0,true⟩)
  else allBelow (fun h => f ⟨false,n,h,false⟩) (n+1)

theorem three (f : ℕ → Bool) :
    allBelow f 3 = (f 0 && f 1 && f 2) := by
  change (f 2 && (f 1 && (f 0 && true))) = _
  simp only [Bool.true_and,Bool.and_assoc,Bool.and_comm]

theorem answer_eq (p : Payload) (i j : Label) (a b c d e f g u k x y n : ℕ) (E : Bool) :
    answer p i.val j.val a b c d e f g u k x y n E =
    via (Light.atKey p i j a b c d e f g u k) x y n E := by
  rw [← factor_eq]
  cases E
  · simp only [answer,via,Bool.false_eq_true,if_false,force]
    rfl
  · simp only [answer,via,if_true,three]
    rfl

theorem low_eq (x y : ℕ) : low x y = min x y - 4 := by
  unfold low
  by_cases h : x < y
  · rw [Nat.blt_eq.mpr h,min_eq_left h.le]; rfl
  · rw [Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp h),min_eq_right (Nat.le_of_not_gt h)]; rfl

theorem high_eq (x y : ℕ) : high x y = max x y - 4 := by
  unfold high
  by_cases h : x < y
  · rw [Nat.blt_eq.mpr h,max_eq_right h.le]; rfl
  · rw [Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp h),max_eq_left (Nat.le_of_not_gt h)]; rfl

theorem valid_eq (l r c : ℕ) (e : Bool) :
    validKey l r c e = Batch.validKind ⟨e.toNat,l,r,c⟩ := by cases e <;> rfl

theorem key_eq (l r c : ℕ) (e : Bool) :
    key l r c e = Scalar.Kind.key ⟨e.toNat,l,r,c⟩ :=
  (Nat.add_assoc _ _ _).symm

theorem cell_eq (q : ℕ) (p : Payload) (i j : Label) (h : i < j) (a b c d e f g : ℕ) :
    evalCell p i.val j.val a b c d e f g (Speed.degree q i) (Speed.degree q j)
      (Light.shared q i j) (RefStars.connect q i.val j.val) = Light.test q p i j a b c d e f g := by
  let x := Speed.degree q i
  let y := Speed.degree q j
  let n := Light.shared q i j
  let E := edge q i j
  have he : RefStars.connect q i.val j.val = edge q i j := by
    rw [edge,if_pos (Nat.blt_eq.mpr h)]
    rfl
  rw [he,evalCell]
  have hv (f : TypeKey → Bool) : via f x y n E = Simple.compareWith q i j f := rfl
  have hc : (⟨E.toNat,min x y - 4,max x y - 4,n⟩ : Scalar.Kind) = Light.chord q i j := rfl
  simp only [low_eq,high_eq,valid_eq,key_eq]
  rw [hc,Light.test]
  apply congrArg (fun w => Batch.validKind (Light.chord q i j) && w)
  refine congrArg (frcN (Light.chord q i j).key) (funext fun k => ?_)
  refine congrArg (frcN (width a b c d e f g)) (funext fun u => ?_)
  exact (answer_eq p i j a b c d e f g u k x y n E).trans (hv _)

theorem field_eq (m : ℕ) (i j : Label) :
    field (slot 920 m j.val) (Nat.mul 40 i.val) = slot40 m i j := by
  have h : i.val < 23 := Nat.lt_succ_of_lt i.isLt
  have e : j.val * 23 + i.val = i.val + 23 * j.val := by omega
  have eq := CAP.slot_row 40 23 m j.val i.val h
  rw [e] at eq
  exact eq

def point (q : ℕ) (p : Payload) (a b c d e f g i j : ℕ) : Bool :=
  let entry := fun m => field (slot 920 m j) (Nat.mul 40 i)
  let u := Direct.Wide.neigh q i
  let v := Direct.Wide.neigh q j
  evalCell p i j (entry a) (entry b) (entry c) (entry d) (entry e) (entry f) (entry g)
    (Direct.Fast.count u) (Direct.Fast.count v) (Direct.Fast.count (Nat.land u v))
    (RefStars.connect q i j)

theorem stripe_eq (q : ℕ) (p : Payload) (a b c d e f g j : ℕ) :
    stripe q p a b c d e f g j =
      allBelow (fun i => point q p a b c d e f g i j) j := by
  have first := Simple.sevenForce (slot 920 a j) (slot 920 b j) (slot 920 c j)
    (slot 920 d j) (slot 920 e j) (slot 920 f j) (slot 920 g j) (colOp q p j)
  apply first.trans
  rw [colOp,force,force]
  refine congrArg (fun f => allBelow f j) (funext ?_)
  intro i
  let z := fun m => field (slot 920 m j) (Nat.mul 40 i)
  let J := Direct.Wide.neigh q j
  have second := Simple.sevenForce (z a) (z b) (z c) (z d) (z e) (z f) (z g)
    (probe q p i j J (Direct.Fast.count J))
  apply second.trans
  rw [probe,force]
  rfl

theorem point_eq (q : ℕ) (p : Payload) (a b c d e f g : ℕ) (i j : Label) (hij : i < j) :
    point q p a b c d e f g i.val j.val = Light.test q p i j
      (slot40 a i j) (slot40 b i j) (slot40 c i j) (slot40 d i j)
      (slot40 e i j) (slot40 f i j) (slot40 g i j) := by
  simp only [point,field_eq]
  exact cell_eq q p i j hij _ _ _ _ _ _ _

theorem triangular (F : ℕ → ℕ → Bool) (G : Label → Label → Bool)
    (h : ∀ i j : Label, i < j → F i.val j.val = G i j) :
    allBelow (fun j => allBelow (fun i => F i j) j) 22 =
      allPairs (fun i j => !(Nat.blt i.val j.val) || G i j) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro e
    unfold allPairs allV
    apply (allBelow_iff _ _).mpr
    intro i _
    apply (allBelow_iff _ _).mpr
    intro j _
    let u := vertex i
    let v := vertex j
    change (!(Nat.blt u.val v.val) || G u v) = true
    by_cases l : u < v
    · exact (Bool.or_eq_true _ _).mpr (.inr ((h u v l).symm.trans
        ((allBelow_iff _ _).mp ((allBelow_iff _ _).mp e v.val v.isLt) u.val l)))
    · exact (Bool.or_eq_true _ _).mpr (.inl ((Bool.not_eq_true' _).mpr
        (Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp l))))
  · intro e
    apply (allBelow_iff _ _).mpr
    intro j hj
    apply (allBelow_iff _ _).mpr
    intro i hi
    let u : Label := ⟨i,hi.trans hj⟩
    let v : Label := ⟨j,hj⟩
    have a : (!(Nat.blt u.val v.val) || G u v) = true := allPairs_sound e u v
    exact (h u v hi).trans ((Bool.or_eq_true _ _).mp a |>.resolve_left
      (fun k => Bool.false_ne_true (((Bool.not_eq_true' _).mp k).symm.trans (Nat.blt_eq.mpr hi))))

theorem stripe_all (q : ℕ) (p : Payload) (a b c d e f g : ℕ) :
    allBelow (stripe q p a b c d e f g) 22 = allPairs (Light.fix q p a b c d e f g) := by
  rw [funext (stripe_eq q p a b c d e f g)]
  let t := fun i j => Light.test q p i j
    (slot40 a i j) (slot40 b i j) (slot40 c i j) (slot40 d i j)
    (slot40 e i j) (slot40 f i j) (slot40 g i j)
  refine (triangular _ t (point_eq q p a b c d e f g)).trans ?_
  apply congrArg allPairs
  funext i j
  exact congrArg (fun v => !(Nat.blt i.val j.val) || v) (Simple.sevenForce
    (slot40 a i j) (slot40 b i j) (slot40 c i j) (slot40 d i j)
    (slot40 e i j) (slot40 f i j) (slot40 g i j) (Light.test q p i j)).symm

theorem allOK_eq (q : ℕ) (p : Payload) : allOK q p = Light.allOK q p := by
  simp only [allOK,Light.allOK,stripe_all]

end T22.Price.RefCal
