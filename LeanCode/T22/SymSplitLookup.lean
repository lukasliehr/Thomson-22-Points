import T22.SymSplitRoute
import T22.SplitStarTry

noncomputable section
namespace T22.Split.Sym
open CAP CAP.Enum Rank.Labels Layers

def compare (q n : Nat) (i : Vertex) (R : Ring) (s r x p : Nat) :=
  frcN (if Nat.beq p 0 then x else apply9 p x) fun y =>
  frcN (commonArea i.val n) fun z =>
    safe p &&
    Nat.beq (Nat.land (matrix q) z) (Nat.land y z) &&
    Nat.beq (slot 22 y i.val) (activeRow i n R s r) &&
    Nat.beq (slot 22 y n) (freshRow i R s r)

def lookup (b : Flat) (q n : Nat) (i : Vertex) (R : Ring) (s r t : Nat) :=
  frcN (Nat.land 2147483647 t) fun k =>
  Nat.blt k b.size &&
    (frcN (unpack (b.key k)) fun x => frcN (Nat.shiftRight t 31) fun p =>
      compare q n i R s r x p)

theorem selected (p x : ℕ) :
    (if Nat.beq p 0 then x else apply9 p x) = route switches p x := by
  split
  · rename_i h
    rw [Nat.beq_eq.mp h,zero_route]
  · exact apply9_eq p x

theorem compare_generic (p x z : ℕ) (f : ℕ → ℕ → Bool → Bool) :
    (frcN (if Nat.beq p 0 then x else apply9 p x) fun y => frcN z fun a => f y a (safe p)) =
      f (route switches p x) z (passes switches p) := by
  rw [forced,forced,selected,safe_eq]

theorem compare_eq (q n : ℕ) (i : Vertex) (R : Ring) (s r t p : ℕ) :
    compare q n i R s r (matrix t) p = Layers.pay q n i R s r t p := by
  exact (compare_generic p (matrix t) (commonArea i.val n) (fun y z ok =>
    ok && Nat.beq (Nat.land (matrix q) z) (Nat.land y z) &&
    Nat.beq (slot 22 y i.val) (activeRow i n R s r) &&
    Nat.beq (slot 22 y n) (freshRow i R s r))).trans (pay_eq q n i R s r t p).symm

theorem unpack_force {α : Type} (g : Graph) (p : ℕ) (f : ℕ → ℕ → α) :
    (frcN (unpack g) fun x => frcN p fun y => f x y) = f (matrix (decorate g)) p :=
  (forced _ (fun x => frcN p fun y => f x y)).trans
    ((forced p (f (unpack g))).trans (congrArg (fun n => f n p) (matrix_eq g)))

theorem lookup_eq (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) (s r t : ℕ) :
    lookup b q n i R s r t = Layers.lookup b q n i R s r t := by
  let k := Nat.land 2147483647 t
  let p := Nat.shiftRight t 31
  let f := fun k => Nat.blt k b.size &&
    (frcN (unpack (b.key k)) fun x => frcN p fun y => compare q n i R s r x y)
  exact (forced k f).trans (congrArg (Nat.blt k b.size && ·)
    ((unpack_force (b.key k) p (compare q n i R s r)).trans (compare_eq q n i R s r (b.row k) p)))

def compareStar (z y p : ℕ) :=
  if Nat.beq p 0 then Nat.beq z y
  else safe p && Nat.beq z (apply9 p y)

def look (dst : Flat) (z w : ℕ) :=
  frcN (Nat.land w 2147483647) fun k =>
  Nat.blt k dst.size &&
    (frcN (unpack (dst.key k)) fun y =>
      frcN (Nat.shiftRight w 31) fun p => compareStar z y p)

theorem compareStar_eq (z y p : ℕ) : compareStar z y p = Stars.compare z y p :=
  by simp only [compareStar,Stars.compare,safe_eq,apply9_eq,via_eq]

theorem look_eq (dst : Flat) (z w : ℕ) : look dst z w = Stars.look dst z w :=
  let k := Nat.land w 2147483647
  let p := Nat.shiftRight w 31
  let f := fun k => Nat.blt k dst.size &&
    (frcN (unpack (dst.key k)) fun y => frcN p fun a => compareStar z y a)
  (forced k f).trans (congrArg (Nat.blt k dst.size && ·)
    ((unpack_force (dst.key k) p (compareStar z)).trans (compareStar_eq z _ p)))

theorem look_ok {dst : Flat} {z w : ℕ} (h : look dst z w = true) :
    ∃ t, Same (Word (Stars.row z)) (edge t) ∧ t ∈ dst.list :=
  Stars.look_ok ((look_eq _ _ _).symm.trans h)

end T22.Split.Sym
