import T22.ParamSparseTile
import T22.PriceChartReuseSound

/-! Use the same scalar price arrays for all four markings of a face
and for the sparse tensor comparisons within each marking. -/
noncomputable section
namespace T22.Price.Chart.Batch.Focus
open CAP CAP.Enum Rank.Labels Strong
open Tri (Weight Vec Index)
set_option maxHeartbeats 900000
set_option Elab.async false
set_option maxRecDepth 12000

def test (w : Bool) (g : Weight) (x y z : ℕ) :=
  Rapid.small g && frcN (Reuse.board w g x y z) fun v =>
    seek w g x y z v 10 0 (Affine.count w)

def faceOK (q : ℕ) (d : Detail) (i j k : Vertex) :=
  let C := Fast.weight d i j k false
  let a := Nat.beq (Speed.degree q i) 4
  let b := Nat.beq (Speed.degree q j) 4
  let c := Nat.beq (Speed.degree q k) 4
  frcN (Rapid.scalarN C.a) fun x =>
    frcN (Rapid.scalarN C.b) fun y =>
      frcN (Rapid.scalarN C.c) fun z =>
        test false C x y z &&
        (b || c || test true (Fast.weight d i j k true) x y z) &&
        (a || c || test true (Fast.weight d j i k true) y x z) &&
        (a || b || test true (Fast.weight d k i j true) z x y)

def here (q : ℕ) (d : Detail) (i j k : Vertex) :=
  !Nat.blt j.val k.val || faceOK q d i j k

def rig (q : ℕ) (d : Detail) (i j : Vertex) :=
  if Nat.blt i.val j.val && edge q i j then
    Nat.beq (Fast.hits q i j) 2 && here q d i j (d.input.atFst i j) &&
      here q d i j (d.input.atSnd i j)
  else true

theorem and_eq_of {k u v : Bool} (h : k = true → u = v) : (k && u) = (k && v) := by
  cases k
  · rfl
  · rw [h rfl]

theorem test_eq (w : Bool) (g : Weight) (a b c : Vec)
    (ha : g.a = a) (hb : g.b = b) (hc : g.c = c) :
    test w g (Rapid.scalarN a) (Rapid.scalarN b) (Rapid.scalarN c) =
      Reuse.test w g (Rapid.scalarN a) (Rapid.scalarN b) (Rapid.scalarN c) := by
  subst a b c
  exact and_eq_of (k := Rapid.small g) fun hs =>
    congrArg (fun f : ℕ → Bool => frcN (Reuse.board w g (Rapid.scalarN g.a) (Rapid.scalarN g.b)
      (Rapid.scalarN g.c)) f)
      (funext fun v => seek_eq (w := w) (Rapid.small_ok hs) v 10 0 (Affine.count w))

theorem forceThree (x y z : ℕ) (f g : ℕ → ℕ → ℕ → Bool)
    (h : f x y z = g x y z) :
    (frcN x fun a => frcN y fun b => frcN z fun c => f a b c) =
      (frcN x fun a => frcN y fun b => frcN z fun c => g a b c) := h

theorem chain {a b c d e f g h p q r : Bool} (ha : a = e) (hb : b = f)
    (hc : c = g) (hd : d = h) :
    (a && (p || b) && (q || c) && (r || d)) =
      (e && (p || f) && (q || g) && (r || h)) := by rw [ha,hb,hc,hd]

variable {q : ℕ} {d : Detail} {i j k : Vertex}

theorem face_eq (q : ℕ) (d : Detail) (lt : i < j) (gt : j < k) :
    faceOK q d i j k = Reuse.faceOK q d i j k := by
  let b := Fast.weight d i j k false
  have ik := lt.trans gt
  have h₀ := test_eq false b b.a b.b b.c rfl rfl rfl
  have h₁ : test true (Fast.weight d i j k true) (Rapid.scalarN b.a) (Rapid.scalarN b.b) (Rapid.scalarN b.c) =
      Reuse.test true (Fast.weight d i j k true) (Rapid.scalarN b.a) (Rapid.scalarN b.b) (Rapid.scalarN b.c) := by
    apply test_eq <;> simp only [b,Fast.weight,Part.merge,Fast.part,lt,gt,ik.asymm,if_true,if_false,
      Fast.oriented,Part.reverse]
  have h₂ : test true (Fast.weight d j i k true) (Rapid.scalarN b.b) (Rapid.scalarN b.a) (Rapid.scalarN b.c) =
      Reuse.test true (Fast.weight d j i k true) (Rapid.scalarN b.b) (Rapid.scalarN b.a) (Rapid.scalarN b.c) := by
    apply test_eq <;> simp only [b,Fast.weight,Part.merge,Fast.part,lt,gt,ik,lt.asymm,gt.asymm,ik.asymm,
      if_true,if_false,Fast.oriented,Part.reverse]
  have h₃ : test true (Fast.weight d k i j true) (Rapid.scalarN b.c) (Rapid.scalarN b.a) (Rapid.scalarN b.b) =
      Reuse.test true (Fast.weight d k i j true) (Rapid.scalarN b.c) (Rapid.scalarN b.a) (Rapid.scalarN b.b) := by
    apply test_eq <;> simp only [b,Fast.weight,Part.merge,Fast.part,lt,gt,ik.asymm,if_true,if_false,
      Fast.oriented,Part.reverse]
  unfold faceOK Reuse.faceOK
  refine forceThree _ _ _ _ _ ?_
  exact chain h₀ h₁ h₂ h₃

theorem here_eq (q : ℕ) (d : Detail) (lt : i < j) (k : Vertex) :
    here q d i j k = Reuse.here q d i j k := by
  by_cases e : j < k
  · rw [here,Reuse.here,face_eq q d lt e]
  have h : Nat.blt j.val k.val = false := Bool.eq_false_iff.mpr fun z => e (Nat.blt_eq.mp z)
  simp only [here,Reuse.here,h,Bool.not_false,Bool.true_or]

theorem rig_eq (q : ℕ) (d : Detail) : rig q d = Reuse.rig q d := by
  funext i j
  unfold rig Reuse.rig
  split
  next h =>
    have lt : i < j := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1
    rw [here_eq q d lt,here_eq q d lt]
  rfl

theorem record {n a : ℕ} (h : Book.ticketOK (Census.weak.row n) d a = true)
    (e : Done rig (Census.weak.row n) d 0 22) : Book.Receipt n :=
  Reuse.record h (by
    unfold Done at e ⊢
    rw [rig_eq] at e
    exact e)

end T22.Price.Chart.Batch.Focus
#print axioms T22.Price.Chart.Batch.Focus.record
