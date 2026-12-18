import T22.SplitPop

/-! Fast strict-improvement witness for an omitted split. The five labels
x,y,c,d,w are only proposals. Two bit-set inclusions certify that the better
edge is on no induced four-cycle. -/
noncomputable section
open Finset T22.Rank.Labels
namespace T22.Split.Layers

abbrev Table := Vertex → Nat
def Word (m : Table) : AdjTable := fun i j => (m i).testBit j.val
def testEdge (m : Table) (i j : Vertex) := Nat.beq (bit (m i) j.val) 1
def triangle (x y z : Vertex) :=
  Nat.lor (Nat.shiftLeft 1 x.val) (Nat.lor (Nat.shiftLeft 1 y.val) (Nat.shiftLeft 1 z.val))
def included (x y : Nat) := Nat.beq (Nat.lor x y) y

def corners (m : Table) (x y a b : Vertex) :=
  (a != b) && testEdge m x a && testEdge m y a && testEdge m x b && testEdge m y b

def noSquare (m : Table) (x y a b w : Vertex) :=
  testEdge m x y && included (m x) (Nat.lor (Nat.shiftLeft 1 y.val) (triangle a b w)) &&
    included (Nat.land (m w) (m y)) (triangle x a b)

variable {m : Table} {x y a b w : Vertex}

theorem triangle_mem (x y z j : Vertex) :
    (triangle x y z).testBit j.val = true ↔ x = j ∨ y = j ∨ z = j :=
  by simp only [show triangle x y z =
    (1 <<< x.val) ||| ((1 <<< y.val) ||| (1 <<< z.val)) from rfl,
    Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,Fin.val_inj]

theorem incl {u v : Nat} (h : included u v = true) (i : ℕ)
    (t : u.testBit i = true) : v.testBit i = true :=
  have e : u ||| v = v := Nat.eq_of_beq_eq_true h
  (congrArg (fun z => Nat.testBit z i) e).symm.trans
      ((Nat.testBit_or _ _ _).trans (Bool.or_eq_true_iff.mpr (.inl t)))

theorem corners_ok (h : corners m x y a b = true) : Corners (Word m) x y a b :=
  by simpa only [Corners,Word,corners,Bool.and_eq_true,bne_iff_ne,testEdge,bit_iff,and_assoc] using h

theorem noSquare_ok (h : noSquare m x y a b w = true)
    (hx : Corners (Word m) x y a b) : Mesh.Good (Word m) x y :=
  let ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
  let ⟨adj,h₂⟩ := Bool.and_eq_true_iff.mp h₀
  ⟨(bit_iff _ _).symm.trans adj,fun i j iy jx xi yi xj yj =>
    have wide : ((1 <<< y.val) ||| triangle a b w).testBit i.val = true :=
      incl h₂ _ xi
    have ne {s t : Vertex} (p : Word m s t = true) {k} (q : Word m s k = false) : t ≠ k :=
      fun e => Bool.false_ne_true (q.symm.trans (e ▸ p))
    have eq : w = i :=
      have rest := (Bool.or_eq_true_iff.mp ((Nat.testBit_or _ _ _).symm.trans wide)).resolve_left
        (fun e => iy.symm (Fin.ext (by simpa only [Nat.one_shiftLeft,Nat.testBit_two_pow,
          decide_eq_true_eq] using e)))
      ((triangle_mem _ _ _ _).mp rest).resolve_left (ne hx.2.2.1 yi)
        |>.resolve_left (ne hx.2.2.2.2 yi)
    Bool.eq_false_iff.mpr fun ij =>
      have narrow : (triangle x a b).testBit j.val = true :=
        incl h₁ _ ((Nat.testBit_and _ _ _).trans (Bool.and_eq_true_iff.mpr
          ⟨show (m w).testBit j.val = true from eq.symm ▸ ij,yj⟩))
      ((triangle_mem _ _ _ _).mp narrow).elim jx.symm
        (fun h => h.elim (ne hx.2.1 xj) (ne hx.2.2.2.1 xj))⟩

theorem pop_degree (m : Table) (x : Vertex) :
    population (m x) = (hood (Word m) x).card :=
  have hit (j : Vertex) : ((m x).testBit j.val).toNat =
      if Word m x j = true then 1 else (0 : ℕ) :=
    by unfold Word; cases (m x).testBit j.val <;> rfl
  (pop22 _).trans
    ((sum_congr rfl (fun j _ => hit j)).trans (by rw [sum_boole,Nat.cast_id];rfl))

def cost (m : Table) (x y a b : Vertex) :=
  priority (population (m x)) (population (m y)) (population (m a)) (population (m b))

theorem cost_eq (m : Table) (x y a b : Vertex) : cost m x y a b = rank (Word m) x y a b :=
  by simp only [cost,pop_degree,rank]

/-- A five-label witness takes 25 bits. The contraction that generated
the child uses the known two endpoints of the split. -/
def probe (m : Table) (i z a b x y c d w : Vertex) :=
  corners m i z a b && corners m x y c d && noSquare m x y c d w &&
    Nat.blt (cost m x y c d) (cost m i z a b)

theorem probe_sound {i z c d : Vertex} (h : probe m i z a b x y c d w = true) :
    ¬ Best (Word m) i z :=
  let ⟨rest,smaller⟩ := Bool.and_eq_true_iff.mp h
  let ⟨cornersBoth,square⟩ := Bool.and_eq_true_iff.mp rest
  let ⟨r,s⟩ := Bool.and_eq_true_iff.mp cornersBoth
  have le : rank (Word m) x y c d < rank (Word m) i z a b :=
    by simpa only [cost_eq] using Nat.blt_eq.mp smaller
  fun f => le.not_ge (f _ _ (corners_ok r) _ _ _ _ (noSquare_ok square (corners_ok s)) (corners_ok s))

def activeRows (g n : Graph) (i : Vertex) (R : Ring) (s r : Nat) : Table :=
  fun j => splitRow g n i R s r j.val

theorem rows_ok {q n : Nat} {i : Vertex} {R : Ring} {s r : Nat}
    (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d) :
    Word (activeRows q n i R s r) = newEdge q n i R s r :=
  funext fun _ => funext fun _ => splitRow_bit hq hn hi hc hp hs hr _ _

end T22.Split.Layers
