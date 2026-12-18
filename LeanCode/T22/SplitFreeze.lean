import T22.SplitProof

/-! Materialize intermediate words before passing them on to the next
mask or comparison. Inspired by N16.Graph.Fan.Fast and Tail.Fast. -/
noncomputable section
open CAP CAP.Enum
namespace T22.Split.Layers
open T22.Rank.Labels

def save (x : Nat) (f : Nat → Nat) : Nat := Nat.casesOn x (f 0) (fun k => f (Nat.succ k))
def use (x : Nat) (f : Nat → Bool) : Bool := Nat.casesOn x (f 0) (fun k => f (Nat.succ k))

theorem save_eq (x : Nat) (f : Nat → Nat) : save x f = f x := by cases x <;> rfl
theorem use_eq (x : Nat) (f : Nat → Bool) : use x f = f x := by cases x <;> rfl

def evaluate : List (ℕ × ℕ) → ℕ → ℕ
  | [],x => x
  | (d,m)::l,x => save (swapWord x d m) (evaluate l)

theorem evaluate_eq (l : List (ℕ × ℕ)) (x : ℕ) :
    evaluate l x = Decode.mix l x := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨d,m⟩ := e
    rw [evaluate,save_eq,ih,Decode.mix]

def ready (q : Graph) := Nat.beq (matrix q) (evaluate Decode.switches6 (Decode.copies q))

theorem ready_eq (q : Graph) : ready q = Decode.valid q :=
  congrArg (Nat.beq (matrix q)) (evaluate_eq _ _)

def layouts : Bank → Bool
  | .leaf g => ready g
  | .branch _ a b => layouts a && layouts b

theorem layouts_eq (b : Bank) : layouts b = b.layouts := by
  induction b with
  | leaf g => exact ready_eq g
  | branch _ a b ha hb => exact congrArg₂ Bool.and ha hb

def via : List ℕ → ℕ → ℕ → ℕ
  | [],_,x => x
  | d::l,p,x => save (stage x d (Nat.land 2097151 p)) (via l (Nat.shiftRight p 21))

theorem via_eq (l : List ℕ) (p x : ℕ) :
    via l p x = route l p x := by
  induction l generalizing x p with
  | nil => rfl
  | cons d l ih => rw [via,save_eq,ih,route]

def matchBits (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (t code : Nat) :=
  use (via switches code (matrix t)) fun y =>
  use (commonArea i.val n) fun z =>
    passes switches code &&
    Nat.beq (Nat.land (matrix q) z) (Nat.land y z) &&
    Nat.beq (slot 22 y i.val) (activeRow i n R s r) &&
    Nat.beq (slot 22 y n) (freshRow i R s r)

theorem matchBits_eq (q n : Nat) (i : Vertex) (R : Ring) (s r t code : Nat) :
    matchBits q n i R s r t code = compare q n i R s r t code := by
  simp only [matchBits, use_eq, via_eq, compare]

def settled (b : Bank) (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) :=
  use (ticket R s r) fun w =>
  match b.lookup (Nat.land 2147483647 w) with
  | none => false
  | some t => matchBits q n i R s r t (Nat.shiftRight w 31)

theorem settled_eq (b : Bank) (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) :
    settled b q n i R s r = paid b q n i R s r := by
  simp only [settled, use_eq, paid, matchBits_eq]
  rfl

def readyRow (b : Bank) (n : Nat) (a : Row) :=
  ready a.g && allBelow (fun j => match a.rings[j]? with
    | none => false
    | some R => checkLink a.g n (vertex j) R &&
       scan (settled b a.g n (vertex j) R) R) n

theorem readyRow_eq (b : Bank) (n : Nat) (a : Row) :
    readyRow b n a = accepts b n a :=
  have e : settled b a.g n = paid b a.g n :=
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => settled_eq _ _ _ _ _ _ _
  by simp only [readyRow, ready_eq, e, accepts, allRings]; rfl

theorem fast_part {b : Bank} {n : Nat} {rows : List Row} (h : allList (readyRow b n) rows = true) :
    Part n (rows.map Row.g) b :=
  part (show allList (accepts b n) rows = true from
    (show readyRow b n = accepts b n from funext (readyRow_eq b n)) ▸ h)


end T22.Split.Layers
