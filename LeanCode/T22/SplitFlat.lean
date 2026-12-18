import T22.SplitPacket

/-! Compressed target banks. A stored target uses only the high
triangular bits of graph6. The orientation masks are synthesized from
these bits, so they require neither storage nor a second table proof. -/
noncomputable section
open CAP CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers

def decorate (g : Graph) :=
  Nat.add (plain g) (Nat.shiftLeft (evaluate Decode.switches6 (Decode.copies g)) 234)

theorem plain_decorate (g : Graph) : plain (decorate g) = plain g := by
  change ((g % 2^234) + (_ <<< 234)) % 2^234 = g % 2^234
  rw [Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,Nat.mod_mod]

theorem decorated_layout (g : Graph) : layout (decorate g) = true :=
  have ep : 0 < (2:ℕ)^234 := by decide
  have e : matrix (decorate g) = Decode.decode (decorate g) := by
    change ((g % 2^234) + (_ <<< 234)) >>> 234 = _
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ ep,
      Nat.div_eq_of_lt (Nat.mod_lt _ ep),Nat.zero_add,evaluate_eq,Decode.decode]
    simp only [Decode.copies,plain_decorate]
  Decode.sound (Nat.beq_eq.mpr e)

structure Flat where
  size : ℕ
  key : ℕ → ℕ

def Flat.row (f : Flat) (j : ℕ) : Graph := decorate (f.key j)
def Flat.list (f : Flat) := (List.range f.size).map f.row

theorem Flat.contains (f : Flat) {j : ℕ} (hj : j < f.size) : f.row j ∈ f.list :=
  List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩

theorem zero_route (l : List ℕ) (x : ℕ) : route l 0 x = x := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp [route,stage,stretch,swapWord,ih]

theorem zero_pass : passes switches 0 = true := by decide +kernel

def direct (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (t : Nat) :=
  use (matrix t) fun y =>
  use (commonArea i.val n) fun z =>
    Nat.beq (Nat.land (matrix q) z) (Nat.land y z) &&
    Nat.beq (slot 22 y i.val) (activeRow i n R s r) &&
    Nat.beq (slot 22 y n) (freshRow i R s r)

theorem direct_eq (q n : Nat) (i : Vertex) (R : Ring) (s r t : Nat) :
    direct q n i R s r t = compare q n i R s r t 0 := by
  simp only [direct, use_eq, compare, zero_route, zero_pass, Bool.true_and]

def pay (q n : Nat) (i : Vertex) (R : Ring) (s r t code : Nat) :=
  if Nat.beq code 0 then direct q n i R s r t else matchBits q n i R s r t code

theorem pay_eq (q n : Nat) (i : Vertex) (R : Ring) (s r t code : Nat) :
    pay q n i R s r t code = compare q n i R s r t code :=
  if h : Nat.beq code 0 = true then by rw [pay,if_pos h,Nat.beq_eq.mp h,direct_eq]
  else by rw [pay,if_neg h,matchBits_eq]

def lookup (b : Flat) (q n : Nat) (i : Vertex) (R : Ring) (s r t : Nat) :=
  let k := Nat.land 2147483647 t
  Nat.blt k b.size && pay q n i R s r (b.row k) (Nat.shiftRight t 31)

variable {b : Flat} {q n : ℕ} {i : Vertex} {R : Ring} {s r : ℕ}
theorem lookup_sound
    (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d) (t : Nat)
    (ok : lookup b q n i R s r t = true) :
    ∃ g ∈ b.list, Same (newEdge q n i R s r) (edge g) :=
  let k := Nat.land 2147483647 t
  let ⟨valid,p⟩ := Bool.and_eq_true_iff.mp ok
  have e : compare q n i R s r (b.row k) (Nat.shiftRight t 31) = true :=
    (pay_eq _ _ _ _ _ _ _ _).symm.trans p
  ⟨_,b.contains (Nat.blt_eq.mp valid),compare_sound hq (decorated_layout _) hn hi hc hp hs hr e⟩

end T22.Split.Layers
