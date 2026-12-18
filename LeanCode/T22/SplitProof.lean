import T22.SplitBank
import T22.SplitOrder

/-! Each source row supplies the cyclic order of each link and one routed
target word for each nonconsecutive pair. The complement of the open arc is
handled by the endpoint-swap proof. The target words have 31 index bits and
nine independent 21-bit switching masks. -/
noncomputable section
namespace T22.Split.Layers
open CAP CAP.Enum T22.Rank.Labels

def ticket (R : Ring) (s r : Nat) : Nat :=
  slot 220 (Nat.shiftRight R.order.rev 110) (address s r)

def paid (b : Bank) (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) : Bool :=
  let w := ticket R s r
  match b.lookup (Nat.land 2147483647 w) with
  | none => false
  | some t => compare q n i R s r t (Nat.shiftRight w 31)

def scan (f : ℕ → ℕ → Bool) (R : Ring) : Bool :=
  allBelow (fun r => allBelow (fun s => !legal R s r || f s r) (Nat.sub r 1)) R.d

def allRings (q n : Nat) (rs : List Ring) (f : Vertex → Ring → Bool) : Bool :=
  Decode.valid q && allBelow (fun i => match rs[i]? with
    | none => false
    | some R => checkLink q n (vertex i) R && f (vertex i) R) n

def accepts (b : Bank) (n : Nat) (a : Row) :=
  allRings a.g n a.rings fun i R => scan (paid b a.g n i R) R

variable {b : Bank} {q n : ℕ} {i : Vertex} {R : Ring} {s r : ℕ} {f : ℕ → ℕ → Bool}
variable {H : AdjTable} {rs : List Ring} {F : Vertex → Ring → Bool}

theorem paid_sound (hb : b.good = true) (hl : b.layouts = true)
    (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d) (matchH : Same (newEdge q n i R s r) H)
    (ok : paid b q n i R s r = true) : ∃ t ∈ b.list, Same (edge t) H :=
  let k := Nat.land 2147483647 (ticket R s r)
  match h : b.lookup k with
  | none =>
    have u : paid b q n i R s r = false := by simp only [paid,show b.lookup (Nat.land 2147483647 (ticket R s r)) = none from h]
    False.elim (Bool.false_ne_true (u.symm.trans ok))
  | some t =>
    have ht : t ∈ b.list := List.mem_of_getElem? ((b.correct hb k).symm.trans h)
    have hu : compare q n i R s r t (Nat.shiftRight (ticket R s r) 31) = true :=
      by simpa only [paid,show b.lookup (Nat.land 2147483647 (ticket R s r)) = some t from h] using ok
    let ⟨p,ep⟩ := compare_sound hq (Bank.checked hl ht) hn hi hc hp hs hr hu
    let ⟨g,eg⟩ := matchH
    ⟨t,ht,p.symm.trans g,fun a d => by simpa only [Equiv.trans_apply,p.apply_symm_apply]
      using (ep (p.symm a) (p.symm d)).symm.trans (eg (p.symm a) (p.symm d))⟩

theorem scan_sound (ok : scan f R = true) (hs : s+2 ≤ r) (hr : r < R.d)
    (hne : ¬(s=0 ∧ r+1=R.d)) : f s r = true :=
  have h := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp ok r hr) s
    (show s < r-1 by omega)
  have e : legal R s r = true := by simp [legal,Nat.ble_eq,hs]; omega
  (Bool.or_eq_true_iff.mp h).resolve_left (by simp [e])

theorem links (ok : allRings q n rs F = true) (hi : i.val < n) :
    ∃ R, checkLink q n i R = true ∧ F i R = true :=
  have h := (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp ok).2 i.val hi
  have e : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  match y : rs[i.val]? with
  | none => False.elim (by simp [y] at h)
  | some R => ⟨R,by simpa only [y,e,Bool.and_eq_true] using h⟩

theorem active (hn : n < 22) (ok : allRings q n rs F = true) : Prefix n q :=
  fun j hj =>
    let ⟨R,hr,_⟩ := links ok hj
    have hc := (links_ok hn (Decode.sound (Bool.and_eq_true_iff.mp ok).1) hr).1
    have h := (Bool.and_eq_true_iff.mp hc).1
    have ht := (Bool.and_eq_true_iff.mp h).1
    have h4 : 4 ≤ R.d := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2
    ⟨R.order.fn 0,(eq_of_beq (allV_sound (Bool.and_eq_true_iff.mp h).2 0)).trans
      (Nat.blt_eq.mpr (show 0 < R.d by omega))⟩

theorem realize (hn : n < 22) (ok : allRings q n rs F = true)
    (hs : SplitOf q n H) :
    ∃ (i : Vertex) (R : Ring) (s r : ℕ), i.val < n ∧ cycles q n i R = true ∧
      prefixOK R = true ∧ F i R = true ∧ s+2 ≤ r ∧ r < R.d ∧
      ¬(s=0 ∧ r+1=R.d) ∧ Same (newEdge q n i R s r) H :=
  let ⟨i,_,_,_,hi,cut,graphs⟩ := hs
  let ⟨R,hr,hf⟩ := links ok hi
  let ⟨hc,hp⟩ := links_ok hn (Decode.sound (Bool.and_eq_true_iff.mp ok).1) hr
  have a := (Bool.and_eq_true_iff.mp hc).1
  have t := (Bool.and_eq_true_iff.mp a).1
  have hcard := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp t).2
  let p := R.order.perm (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1
  have link : Link (edge q) i R.d p :=
    ⟨hcard.trans hn, fun j => (congrArg (· = true)
      (eq_of_beq (allV_sound (Bool.and_eq_true_iff.mp a).2 j))).to_iff.trans Nat.blt_eq.to_iff,
      (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp hc).2⟩
  let ⟨s,r,e₁,e₂,e₃,e₄⟩ := convert_cut (R := R) link (fun _ => rfl) cut graphs
  ⟨i,R,s,r,hi,hc,hp,hf,e₁,e₂,e₃,e₄⟩

def Covers (n : ℕ) (src : List Graph) : Prop :=
  ∀ H, Stack n H → ∃ q ∈ src, Same (edge q) H

def Part (n : ℕ) (src : List Graph) (b : Bank) :=
  ∀ q ∈ src, ∃ row, row.g = q ∧ accepts b n row = true

theorem part {rows : List Row} (h : allList (accepts b n) rows = true) :
    Part n (rows.map Row.g) b :=
  fun _ hg =>
    let ⟨r,hr,e⟩ := List.mem_map.mp hg
    ⟨r,e,(allList_iff _ _).mp h r hr⟩

theorem Part.join {a c : List Graph} (x : Part n a b) (y : Part n c b) :
    Part n (a ++ c) b := fun q h => (List.mem_append.mp h).elim (x q) (y q)

theorem Covers.next {l : List Graph} (hn : 6 ≤ n ∧ n < 22) (h : Covers n l)
    (hg : b.good = true) (hl : b.layouts = true) (ok : Part n l b) :
    Covers (n+1) b.list := by
  intro H hx
  cases hx with
  | oct => omega
  | contract c size prev =>
    obtain ⟨q,hq,u⟩ := h _ prev
    obtain ⟨row,rfl,y⟩ := ok _ hq
    have sp := c.inverse_split hn.2 size u (active hn.2 y)
    obtain ⟨i,R,s,r,hi,hc,hp,hf,hs,hr,ne,e⟩ := realize hn.2 y sp
    exact paid_sound hg hl (Decode.sound (Bool.and_eq_true_iff.mp y).1) hn.2 hi hc hp hs hr
      e (scan_sound hf hs hr ne)

theorem start (q : Graph) (hx : allPairs (fun i j => edge q i j == octahedral i j) = true) :
    Covers 6 [q] := by
  intro H h
  cases h with
  | oct f =>
    obtain ⟨p,hp⟩ := f
    exact ⟨_,List.mem_singleton_self _,p,fun i j =>
      (eq_of_beq (allPairs_sound hx i j)).trans (hp _ _)⟩
  | contract _ _ prev =>
    have small : ∀ n G, Stack n G → 6 ≤ n := by
      intro n G h
      induction h <;> omega
    have := small _ _ prev
    omega

end T22.Split.Layers
