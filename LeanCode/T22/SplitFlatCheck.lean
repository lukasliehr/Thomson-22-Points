import T22.SplitFlat
/-! Packed single-integer parent proofs with compressed targets.
An address is read only when a whole-pivot or single-split mask fails. -/
noncomputable section
open CAP CAP.Enum T22.Rank.Labels Finset
namespace T22.Split.Layers.Flat
def branch (b : Flat) (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) :=
  use (tag R s r) fun w =>
  if Nat.blt w 33554432 then detect q n i R s r w
  else use (payload R (Nat.sub w 33554432)) (lookup b q n i R s r)

variable {b : Flat} {q n : ℕ} {i : Vertex} {R : Ring} {s r : ℕ} {H : AdjTable}
theorem branch_sound 
    (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d)
    (best : Best (newEdge q n i R s r) i (vertex n))
    (ok : branch b q n i R s r = true) :
    ∃ g ∈ b.list, Same (newEdge q n i R s r) (edge g) := by
  simp only [branch,use_eq] at ok
  exact if e : Nat.blt (tag R s r) 33554432 = true then
    False.elim (probe_sound (show probe (activeRows q n i R s r) i (vertex n)
      (R.order.fn (vertex s)) (R.order.fn (vertex r)) (vertex (val (tag R s r) 0))
      (vertex (val (tag R s r) 1)) (vertex (val (tag R s r) 2))
      (vertex (val (tag R s r) 3)) (vertex (val (tag R s r) 4)) = true
      from (if_pos e).symm.trans ok) ((rows_ok hq hn hi hc hp hs hr).symm ▸ best))
  else lookup_sound hq hn hi hc hp hs hr _ ((if_neg e).symm.trans ok)

def family (b : Flat) (q n : Nat) (i : Vertex) (R : Ring) :=
  if Nat.beq R.d 0 then whole q i R.order.fwd
  else checkLink q n i R && scan (branch b q n i R) R

def families (b : Flat) (n : Nat) (a : Row) :=
  ready a.g && allBelow (fun j => match a.rings[j]? with
    | none => false
    | some R => family b a.g n (vertex j) R) n

def Shared (n : ℕ) (src : List Graph) (b : Flat) :=
  ∀ q ∈ src, ∃ row : Row, row.g = q ∧ families b n row = true

theorem Shared.join {n : ℕ} {b : Flat} {a c : List Graph} (x : Shared n a b)
    (y : Shared n c b) : Shared n (a ++ c) b :=
  fun q h => (List.mem_append.mp h).elim (x q) (y q)

variable {row : Row}
theorem family_layout (ok : families b n row = true) : layout row.g = true :=
  Decode.sound ((ready_eq row.g).symm.trans (Bool.and_eq_true_iff.mp ok).1)

theorem family_cases (hn : n < 22) (ok : families b n row = true) (hi : i.val < n) :
    Shortcut (edge row.g) i ∨ ∃ R, cycles row.g n i R = true ∧ prefixOK R = true ∧
      scan (branch b row.g n i R) R = true :=
  have hq := family_layout ok
  have h := (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp ok).2 i.val hi
  have e : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  match y : row.rings[i.val]? with
  | none => False.elim (by simp [y] at h)
  | some R =>
    have u : family b row.g n i R = true := by simpa only [y,e] using h
    if k : Nat.beq R.d 0 = true then
      Or.inl (whole_sound hq (show whole row.g i R.order.fwd = true from
        by simpa only [family,if_pos k] using u))
    else
      have ht : (checkLink row.g n i R && scan (branch b row.g n i R) R) = true :=
        by simpa only [family,if_neg k] using u
      let ⟨p,t⟩ := Bool.and_eq_true_iff.mp ht
      let ⟨hc,hp⟩ := links_ok hn hq p
      Or.inr ⟨R,hc,hp,t⟩

theorem family_prefix (hn : n < 22) (ok : families b n row = true) : Prefix n row.g :=
  fun i hi =>
    (family_cases hn ok hi).elim
      (fun ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ =>
        let ⟨j,hj⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
        ⟨j,hood_mem.mp hj⟩)
      (fun ⟨R,hc,_,_⟩ =>
        have h := (Bool.and_eq_true_iff.mp hc).1
        have ht := (Bool.and_eq_true_iff.mp h).1
        have h4 : 4 ≤ R.d := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2
        ⟨R.order.fn 0,(eq_of_beq (allV_sound (Bool.and_eq_true_iff.mp h).2 0)).trans
          (Nat.blt_eq.mpr (show 0 < R.d by omega))⟩)

theorem cover {l : List Graph} (hn : 6 ≤ n ∧ n < 22) (h : PrefCovers n l)
     (ok : Shared n l b) :
    PrefCovers (n+1) b.list := by
  intro H hx
  cases hx with
  | oct => omega
  | contract c best size prev =>
    obtain ⟨q,hq,u⟩ := h _ prev
    obtain ⟨row,rfl,y⟩ := ok _ hq
    have order := family_prefix hn.2 y
    obtain ⟨i,_,_,_,hi,live,cut,graphs⟩ := c.selected_live best hn.2 size u order
    obtain ⟨R,hc,hp,check⟩ := (family_cases hn.2 y hi).resolve_left live
    obtain ⟨s,r,a,d,k,same,best⟩ := selected_choice hn.2 cut graphs hc
    obtain ⟨t,ht,hs⟩ := branch_sound (family_layout y) hn.2 hi hc hp a d best
      (scan_sound check a d k)
    exact ⟨t,ht,transfer hs same⟩

def compact (b : Flat) (n z : ℕ) :=
  use (Nat.land z (mask 718)) fun q =>
  use (Nat.shiftRight z 718) fun w =>
    ready q && allBelow (fun j => use (Nat.shiftRight w (slot 16 w j)) fun u =>
      family b q n (vertex j) (packetRing u)) n

theorem compact_sound (b : Flat) (n z : ℕ) (h : compact b n z = true) :
    families b n (packet n z) = true := by
  simp only [compact,use_eq,Bool.and_eq_true,allBelow_iff] at h
  exact Bool.and_eq_true_iff.mpr ⟨h.1,(allBelow_iff _ _).mpr fun j hj =>
    by simpa only [packet,List.getElem?_map,
      List.getElem?_eq_getElem (show j < (List.range n).length by simpa using hj),
      List.getElem_range, Option.map_some] using h.2 j hj⟩

theorem compact_block {b : Flat} {n : Nat} {l : List Nat}
    (h : allList (compact b n) l = true) :
    Shared n (l.map wordGraph) b :=
  fun _ hg =>
    let ⟨z,hz,e⟩ := List.mem_map.mp hg
    ⟨packet n z,e,compact_sound b n z ((allList_iff _ _).mp h _ hz)⟩

end T22.Split.Layers.Flat
