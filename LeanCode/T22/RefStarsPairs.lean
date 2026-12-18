import T22.BillSpeedSound

/-! The table number is a function of the common and lost neighbor
counts. Reduce it once before the seven-price comparison so that
every occurrence of one box uses the same literal index. -/

noncomputable section
namespace T22.Price.RefPairs
open CAP CAP.Enum Rank Rank.Labels Replay
open T22.Packed.Fast (force)
open Simple (width accept slot40 compareWith)
open Quick (credit debit)
def direct (q : ℕ) (p : Payload) (i j : Label) (a b c d e f g : ℕ) :=
  frcN (width a b c d e f g) fun u =>
    compareWith q i j fun z =>
      frcN z.index fun r => accept a b c d e f g u (Lanes.shared r) (credit z) (debit p i j z)

def fix (q : ℕ) (p : Payload) (a b c d e f g : ℕ) (i j : Label) : Bool :=
  !(Nat.blt i.val j.val) ||
    (frcN (slot40 a i j) fun A => frcN (slot40 b i j) fun B =>
     frcN (slot40 c i j) fun C => frcN (slot40 d i j) fun D =>
     frcN (slot40 e i j) fun E => frcN (slot40 f i j) fun F =>
     frcN (slot40 g i j) fun G => direct q p i j A B C D E F G)

def allOK (q : ℕ) (p : Payload) :=
  let M := matrix p
  frcN (M 0) fun a => frcN (M 1) fun b => frcN (M 2) fun c =>
  frcN (M 3) fun d => frcN (M 4) fun e => frcN (M 5) fun f =>
  frcN (M 6) fun g => allPairs (fix q p a b c d e f g)


theorem reduce (q : ℕ) (i j : Label) (n : ℕ) (F : ℕ → ℕ → TypeKey → Bool) :
    (frcN n fun u => compareWith q i j fun z => frcN z.index (fun r => F u r z)) =
    (frcN n fun u => compareWith q i j fun z => F u z.index z) :=
  congrArg (frcN n) (funext fun u => congrArg (compareWith q i j)
    (funext fun z => force z.index (fun r => F u r z)))

theorem direct_eq (q : ℕ) (p : Payload) (i j : Label) (a b c d e f g : ℕ) :
    direct q p i j a b c d e f g = Simple.test q p i j a b c d e f g :=
  reduce q i j (width a b c d e f g) (fun u r z =>
    accept a b c d e f g u (Lanes.shared r) (credit z) (debit p i j z))

theorem fix_eq (q : ℕ) (p : Payload) (a b c d e f g : ℕ) :
    fix q p a b c d e f g = Simple.fix q p a b c d e f g := by
  funext i j
  simp only [fix,direct_eq,Simple.fix]

theorem allOK_eq (q : ℕ) (p : Payload) : allOK q p = Simple.allOK q p := by
  simp only [allOK,Simple.allOK,fix_eq]

end T22.Price.RefPairs
