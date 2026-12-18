import T22.Cover

/-! Convert positive and negative masks to constraints on the list of
insertion indicators followed by the closed lower-cut indicators. -/
namespace T22.Endgame
open Thomson22.Cover

structure Condition where
  inserted : List Nat
  fixed : List Nat
  group : List Nat
  minimum : Nat

def word (b : List Bool) := (BitVec.ofBoolListLE b).toNat

theorem bit (b : List Bool) (i : Nat) :
    (word b).testBit i = b.getD i false :=
  BitVec.getLsbD_ofBoolListLE

def Holds (b : List Bool) (c : Condition) : Prop :=
  (∀ i ∈ c.inserted, b.getD i false = true) ∧
  (∀ i ∈ c.fixed, b.getD i false = false) ∧
  c.minimum ≤ c.group.countP (fun i => b.getD i false)

def sufficient (p n : Nat) (c : Condition) : Bool :=
  c.inserted.all p.testBit && c.fixed.all n.testBit &&
    decide (c.minimum ≤ c.group.countP p.testBit)

theorem count_mono {f g : Nat → Bool} (h : ∀ i, f i = true → g i = true)
    (xs : List Nat) : xs.countP f ≤ xs.countP g :=
  List.countP_mono_left (fun i _ => h i)

theorem sufficient_sound {b : List Bool} {p n : Nat} {c : Condition}
    (hc : sufficient p n c = true) (hp : Has (word b) true p)
    (hn : Has (word b) false n) : Holds b c :=
  let ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp hc
  let ⟨h₃,h₄⟩ := Bool.and_eq_true _ _ |>.mp h₁
  let hi : ∀ i, p.testBit i = true → b.getD i false = true :=
    fun i h => (bit b i).symm.trans (hp i h)
  ⟨fun i h => hi i (List.all_eq_true.mp h₃ i h),
   fun i h => (bit b i).symm.trans (hn i (List.all_eq_true.mp h₄ i h)),
   Nat.le_trans (of_decide_eq_true h₂) (count_mono hi c.group)⟩

abbrev Edge := Fin 22 × Fin 22

structure Mesh where
  edges : List Edge
  cuts : List (Edge × Nat)

def Mesh.atEdge (m : Mesh) (i : Nat) : Edge :=
  m.edges.getD i (0,0)

def Mesh.incident (m : Mesh) (v : Fin 22) : List Nat :=
  (List.range m.edges.length).filter fun i =>
    (m.atEdge i).1 == v || (m.atEdge i).2 == v

def Mesh.together (m : Mesh) (i j : Nat) : Bool :=
  let a := m.atEdge i
  let b := m.atEdge j
  let side := fun p q => m.edges.contains (p,q) || m.edges.contains (q,p)
  decide (i < m.edges.length) && decide (j < m.edges.length) && i != j &&
    ((a.1 == b.1 && side a.2 b.2) || (a.1 == b.2 && side a.2 b.1) ||
     (a.2 == b.1 && side a.1 b.2) || (a.2 == b.2 && side a.1 b.1))

/-- The number of insertions leaves at least four incident contacts.
Every three-cycle is a triangular face, with at most one inserted edge. -/
structure Legal (m : Mesh) (b : List Bool) : Prop where
  nonempty : ∃ i ∈ List.range m.edges.length, b.getD i false = true
  degree (v : Fin 22) :
    (m.incident v).countP (fun i => b.getD i false) + 4 ≤ (m.incident v).length
  face (i j : Nat) : m.together i j = true →
    b.getD i false = true → b.getD j false = true → False

variable {m : Mesh} {b : List Bool} {p n : Nat}

theorem Legal.byFace (h : Legal m b) (i j : Nat) (ht : m.together i j = true)
    (hi : p.testBit i = true) (hj : p.testBit j = true) : Forbid (word b) p n :=
  fun hp _ => h.face i j ht ((bit b i).symm.trans (hp i hi)) ((bit b j).symm.trans (hp j hj))

theorem Legal.byDegree (h : Legal m b) (v : Fin 22)
    (hd : (m.incident v).length < (m.incident v).countP p.testBit + 4) :
    Forbid (word b) p n :=
  fun hp _ => Nat.not_lt_of_le (Nat.le_trans (Nat.add_le_add_right
    (count_mono (fun i e => (bit b i).symm.trans (hp i e)) (m.incident v)) 4)
      (h.degree v)) hd

theorem Legal.byNonempty (h : Legal m b)
    (hn : (List.range m.edges.length).all n.testBit = true) : Forbid (word b) p n :=
  fun _ hh =>
    let ⟨i,hi,ht⟩ := h.nonempty
    Bool.false_ne_true ((hh i (List.all_eq_true.mp hn i hi)).symm.trans ((bit b i).trans ht))

def RulesHold (b : List Bool) (rules : List Condition) : Prop :=
  ∀ c ∈ rules, Holds b c → False

theorem RulesHold.exclude {rules : List Condition} (h : RulesHold b rules) (k : Nat)
    (hk : k < rules.length) (hc : sufficient p n rules[k] = true) : Forbid (word b) p n :=
  fun hp hn => h _ (List.getElem_mem hk) (sufficient_sound hc hp hn)


end T22.Endgame
