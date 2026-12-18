import T22.LocalRimKernel

/-! An optional cache for the signed angular supports. Every stored
entry is checked by the kernel. A lookup can return the stored value
only after checking all the input entries and the support index. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Rapid
open T22.Labelled.Kronecker
open CAP.Wsos (Params)

def agrees (a b : Entry) : Bool :=
  Nat.beq a.den b.den && Nat.beq a.deg b.deg && Nat.beq a.bound b.bound && a.num == b.num

theorem agrees_iff {a b : Entry} : agrees a b = true ↔ a = b := by
  cases a; cases b
  simp only [agrees,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq,Entry.mk.injEq]
  tauto

def angle (n : ℕ) (x y z : Code) : Code :=
  match n with
  | 0 => Code.contact false x y z
  | 1 => Code.contact true x y z
  | 2 => Code.opposite false x y z
  | 3 => Code.opposite true x y z
  | 4 => Code.incident false x y z
  | _ => Code.incident true x y z

structure Memo where
  n : ℕ
  P : Params
  x : Code
  y : Code
  z : Code
  value : Entry
  checked : agrees (angle n x y z |>.pack P) value = true

variable {x y z x' y' z' : Code} {P Q : Params}
theorem p_add (x y : Code) (P : Params) : (x+y).pack P = (x.pack P).plus (y.pack P) := rfl
theorem p_sub (x y : Code) (P : Params) : (x-y).pack P = (x.pack P).minus (y.pack P) := rfl
theorem p_mul (x y : Code) (P : Params) : (x*y).pack P = (x.pack P).times (y.pack P) := rfl
theorem p_rat (a : ℤ) (b : ℕ) (P : Params) :
    (Code.rat a b).pack P = Entry.rat a (max 1 b) := rfl
theorem p_cheb (x : Code) (j : ℕ) (P : Params) :
    (x.cheb j).pack P = Kronecker.cheb (x.pack P) j := rfl

theorem same_raw (hx : x.pack P = x'.pack Q) (hy : y.pack P = y'.pack Q)
    (hz : z.pack P = z'.pack Q) : ∀ ts,
    (Code.raw ts x y z).pack P = (Code.raw ts x' y' z').pack Q
  | [] => rfl
  | _::ts => by
    rw [Code.raw,Code.raw,p_add,p_add,same_raw hx hy hz ts]
    simp only [p_mul,p_rat,p_cheb,hx,hy,hz]

theorem same (n : ℕ) (hx : x.pack P = x'.pack Q) (hy : y.pack P = y'.pack Q)
    (hz : z.pack P = z'.pack Q) :
    (angle n x y z).pack P = (angle n x' y' z').pack Q := by
  unfold angle
  split <;> simp only [Code.contact,Code.incident,Code.opposite]
  all_goals
    apply same_raw <;> simp only [Code.strong,Code.inserted,Code.adjacent,p_mul,p_sub,p_rat,hx,hy,hz]

def hit (m : Memo) (n : ℕ) (x y z : Code) (P : Params) :=
  Nat.beq n m.n && agrees (x.pack P) (m.x.pack m.P) &&
    agrees (y.pack P) (m.y.pack m.P) && agrees (z.pack P) (m.z.pack m.P)

def query (m : Memo) (n : ℕ) (x y z : Code) (P : Params) : Entry :=
  if hit m n x y z P then m.value else (angle n x y z).pack P

theorem query_eq (m : Memo) (n : ℕ) (x y z : Code) (P : Params) :
    query m n x y z P = (angle n x y z).pack P := by
  unfold query
  split_ifs with h
  · simp only [hit,Bool.and_eq_true,agrees_iff,Nat.beq_eq] at h
    rw [h.1.1.1]
    exact ((same m.n h.1.1.2 h.1.2 h.2).trans (agrees_iff.mp m.checked)).symm
  · rfl

def cached (f : Params → Memo) (n : ℕ) (x y z : Code) : Code where
  pack P := query (f P) n x y z P
  poly := (angle n x y z).poly
  models P := by rw [query_eq]; exact (angle n x y z).models P

end T22.Labelled.Seal.Marked.Rapid
