import T22.ParamSparseReuse

/-! Use a fixed-depth decision tree for the twelve coefficients of each
axis and keep the packed candidate minimum in natural arithmetic. The
bias already present on the broadcast cancels the usual minimum shift.
Every comparison agrees with the reuse checker on the original ticket. -/
noncomputable section
namespace T22.Price.Chart.Batch.Jet
open CAP Rank.Labels Strong
open Tri (Weight Vec Index Input)
open T22.Price.Chart.Affine (count)
set_option maxRecDepth 14000
set_option maxHeartbeats 900000
set_option Elab.async false

def vec (a b c d e f g h i j k l : ℤ) : Vec := fun u =>
  let x := u.val
  if Nat.blt x 6 then
    if Nat.blt x 3 then
      if Nat.blt x 1 then a else if Nat.blt x 2 then b else c
    else if Nat.blt x 4 then d else if Nat.blt x 5 then e else f
  else if Nat.blt x 9 then
    if Nat.blt x 7 then g else if Nat.blt x 8 then h else i
  else if Nat.blt x 10 then j else if Nat.blt x 11 then k else l

def merge (a b c : Part) (p q r : ℤ) : Weight where
  fixed := a.fixed + b.fixed + c.fixed
  a := a.axes
  b := b.axes
  c := c.axes
  d := vec (p+a.diag-b.diag-c.diag) (q-a.diag+b.diag-c.diag) (r-a.diag-b.diag+c.diag)
    (a.coords 0) (a.coords 1) (a.coords 2) (b.coords 0) (b.coords 1) (b.coords 2)
    (c.coords 0) (c.coords 1) (c.coords 2)

open Replay
def coord (z : Fin 7 → ℤ) (w : ℤ) (s : Fin 5 → ℤ) : Vec :=
  vec (2^30) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (w*s 1) (w*s 2) (w*s 3) (w*s 4)

def oriented (d : Detail) (i j k : Vertex) (a r : Bool) : Part :=
  let p := record d.input.base
  let s := Fast.sign d i j k
  ⟨0 - p.minPair i j - 2^26 * ((if a then p.arc i j + p.arc j i else 0) +
      2 * (if r then p.loss i j else 0)) +
    s * (d.adjust i j + if a then 2^26 * d.share i j 0 else 0),
    coord (get (matrix d.input.base) i j) s (d.share i j),
    link d.input i j k,if a then d.β i j else 0⟩

def part (d : Detail) (i j k : Vertex) (a r : Bool) :=
  if i < j then oriented d i j k a r else (oriented d j i k a r).reverse

def weight (d : Detail) (i j k : Vertex) (w : Bool) :=
  merge (part d j k i w false) (part d k i j false w) (part d i j k false w)
    (d.α i) (d.α j) (d.α k)

theorem vec_eq (a b c d e f g h i j k l : ℤ) :
    vec a b c d e f g h i j k l = ![a,b,c,d,e,f,g,h,i,j,k,l] :=
  funext fun u => by fin_cases u <;> rfl


theorem weight_eq (d : Detail) (i j k : Vertex) (w : Bool) :
    weight d i j k w = Fast.weight d i j k w := by
  simp only [weight,merge,part,oriented,coord,vec_eq,Fast.weight,Part.merge,Fast.part,
    Fast.oriented,Detail.coord_vec]

theorem shift (v k : ℕ) (s t : ℤ) :
    Nat.sub (Nat.add v (Nat.mul k s.toNat)) (Nat.mul k (-s).toNat) =
    ((v:ℤ) - t + (k:ℤ) * s + t).toNat :=
  have split : (s.toNat:ℤ) - (-s).toNat = s := by omega
  (Int.toNat_sub (v + k * s.toNat) (k * (-s).toNat)).symm.trans <|
    congrArg Int.toNat (by
      simp only [Nat.cast_add,Nat.cast_mul,add_sub_assoc,←mul_sub,split]
      ring)

def move (w : Bool) (a : Axis) (v : ℕ) (s : ℤ) :=
  let plus := s.toNat
  let minus := (Int.neg s).toNat
  frcN plus fun p =>
  frcN minus fun n =>
  Rapid.sixN (count w) fun i =>
     Nat.sub (Nat.add (Tile.scatter w a v i) (Nat.mul i.val p)) (Nat.mul i.val n)

def line (w : Bool) (a : Axis) (v : ℕ) (d : Vec) :=
  Int.sub (.ofNat (move w a v (Rapid.direction w a d))) (repeatZ (count w) (2^62))

def board (w : Bool) (g : Weight) (x y z : ℕ) :=
  (repeatZ (count w) (2^63+Rapid.fixed g) + Rapid.lead w g.d +
    line w 0 x g.d + line w 1 y g.d + line w 2 z g.d).toNat

def test (w : Bool) (g : Weight) (x y z : ℕ) :=
  Rapid.small g && frcN (board w g x y z) fun v =>
    Focus.seek w g x y z v 10 0 (Affine.count w)

theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : frcN n f = f n := rfl

theorem min_eq (w : Bool) (a : Axis) (v : ℕ) (s : ℤ) :
    move w a v s =
    Rapid.sixN (count w) (fun u => shifted (count w)
      (Tile.lift w a v u + (u.val:ℤ)*s)) := by
  simp only [move,force_eq]
  exact congrArg (Rapid.sixN (count w)) (funext fun i =>
    shift (Tile.scatter w a v i) i.val s (repeatZ (count w) (2^62)))

theorem line_eq (w : Bool) (a : Axis) (v : ℕ) (d : Vec) :
    line w a v d = Reuse.line w a v d :=
  congrArg (fun x => Int.sub (.ofNat x) (repeatZ (count w) (2^62)))
    (min_eq w a v (Rapid.direction w a d))

theorem board_eq (w : Bool) (g : Weight) (x y z : ℕ) :
    board w g x y z = Reuse.board w g x y z := by simp only [board,Reuse.board,line_eq]

theorem test_eq (w : Bool) (g : Weight) (x y z : ℕ) :
    test w g x y z = Focus.test w g x y z :=
  congrArg (fun u => Rapid.small g && frcN u fun v =>
    Focus.seek w g x y z v 10 0 (Affine.count w)) (board_eq w g x y z)

def faceOK (q : ℕ) (d : Detail) (i j k : Vertex) :=
  let C := weight d i j k false
  let a := Nat.beq (Speed.degree q i) 4
  let b := Nat.beq (Speed.degree q j) 4
  let c := Nat.beq (Speed.degree q k) 4
  frcN (Rapid.scalarN C.a) fun x =>
    frcN (Rapid.scalarN C.b) fun y =>
      frcN (Rapid.scalarN C.c) fun z =>
        test false C x y z &&
        (b || c || test true (weight d i j k true) x y z) &&
        (a || c || test true (weight d j i k true) y x z) &&
        (a || b || test true (weight d k i j true) z x y)

def here (q : ℕ) (d : Detail) (i j k : Vertex) :=
  !Nat.blt j.val k.val || faceOK q d i j k

def rig (q : ℕ) (d : Detail) (i j : Vertex) :=
  if Nat.blt i.val j.val && edge q i j then
    Nat.beq (Fast.hits q i j) 2 && here q d i j (d.input.atFst i j) &&
      here q d i j (d.input.atSnd i j)
  else true

theorem face_eq (q : ℕ) (d : Detail) (i j k : Vertex) :
    faceOK q d i j k = Focus.faceOK q d i j k := by
  simp only [faceOK,Focus.faceOK,weight_eq,test_eq]

theorem rig_eq (q : ℕ) (d : Detail) :
    rig q d = Focus.rig q d :=
  funext fun i => funext fun j => by
    simp only [rig,Focus.rig,here,Focus.here,face_eq]

theorem record {n a : ℕ} {d : Detail} (h : Book.ticketOK (Census.weak.row n) d a = true)
    (e : Done rig (Census.weak.row n) d 0 22) : Book.Receipt n :=
  Focus.record h (by simpa only [Done,rig_eq] using e)

end T22.Price.Chart.Batch.Jet

#print axioms T22.Price.Chart.Batch.Jet.record
