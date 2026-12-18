import T22.SplitFan

/-! Bind the shared witness to the exact parent adjacency matrix. A skipped
pivot still has to be active. The strict valence comparison proves this. -/
noncomputable section
open CAP CAP.Enum T22.Rank.Labels Finset
namespace T22.Split.Layers

def parent (q : Graph) : Table := fun i => slot 22 (matrix q) i.val
theorem parent_eq {q : Graph} (h : layout q = true) : Word (parent q) = edge q :=
  funext fun i => funext fun j => (slot_bit _ i j).trans (layout_bit h i j)

def cheaper (m : Table) (i x y a b w : Vertex) :=
  let coarse := (x != i) && (y != i) && !testEdge m i x && !testEdge m i y
  coarse && corners m x y a b && noSquare m x y a b w &&
  Nat.beq (population (m x)) 4 && Nat.blt (population (m y)) (population (m i))

theorem cheaper_sound {m : Table} {i x y a b w : Vertex}
    (h : cheaper m i x y a b w = true) : Shortcut (Word m) i :=
  let ⟨rest,lo⟩ := Bool.and_eq_true_iff.mp h
  let ⟨flags,four⟩ := Bool.and_eq_true_iff.mp rest
  let ⟨before,sq⟩ := Bool.and_eq_true_iff.mp flags
  let ⟨away,c⟩ := Bool.and_eq_true_iff.mp before
  have avoided : x ≠ i ∧ y ≠ i ∧ Word m i x = false ∧ Word m i y = false :=
    by simpa only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,testEdge,bit_iff,Word,and_assoc]
      using away
  have co := corners_ok c
  ⟨x,y,a,b,noSquare_ok sq co,co,avoided.1,avoided.2.1,avoided.2.2.1,avoided.2.2.2,
   (pop_degree m x).symm.trans (Nat.beq_eq.mp four),
   ((pop_degree m y).symm.trans_lt (Nat.blt_eq.mp lo)).trans_eq (pop_degree m i)⟩

def whole (q : Graph) (i : Vertex) (w : ℕ) :=
  cheaper (parent q) i (vertex (val w 0)) (vertex (val w 1)) (vertex (val w 2))
    (vertex (val w 3)) (vertex (val w 4))

theorem whole_sound {q : Graph} {i : Vertex} {w : ℕ} (hq : layout q = true)
    (h : whole q i w = true) : Shortcut (edge q) i :=
  (parent_eq hq) ▸ (show Shortcut (Word (parent q)) i from cheaper_sound
    (show cheaper (parent q) i (vertex (val w 0)) (vertex (val w 1)) (vertex (val w 2))
      (vertex (val w 3)) (vertex (val w 4)) = true from h))

def family (b : Bank) (q n : Nat) (i : Vertex) (R : Ring) :=
  if Nat.beq R.d 0 then whole q i R.order.fwd
  else checkLink q n i R && scan (branch b q n i R) R

def families (b : Bank) (n : Nat) (a : Row) :=
  ready a.g && allBelow (fun j => match a.rings[j]? with
    | none => false
    | some R => family b a.g n (vertex j) R) n

def Shared (n : ℕ) (src : List Graph) (b : Bank) :=
  ∀ q ∈ src, ∃ row : Row, row.g = q ∧ families b n row = true

theorem shared_block {b : Bank} {n : ℕ} {rows : List Row}
    (h : allList (families b n) rows = true) :
    Shared n (rows.map Row.g) b :=
  fun _ hg =>
    let ⟨r,hr,e⟩ := List.mem_map.mp hg
    ⟨r,e,(allList_iff _ _).mp h r hr⟩

theorem Shared.join {n : ℕ} {b : Bank} {a c : List Graph} (x : Shared n a b)
    (y : Shared n c b) : Shared n (a ++ c) b :=
  fun q h => (List.mem_append.mp h).elim (x q) (y q)

end T22.Split.Layers
