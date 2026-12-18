import T22.SplitFlatCheck

/-! An incoming parent is obtained from the previous packed bank itself.
Each proof block keeps only an interval and the link payloads. -/
noncomputable section
set_option maxRecDepth 12000
open CAP CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers.Flat

def agenda (n g z : ℕ) : Row :=
  ⟨g,(List.range n).map fun j => packetRing (Nat.shiftRight z (slot 16 z j))⟩

def path (b : Flat) (n q z : ℕ) :=
  use q fun g =>
    allBelow (fun j => use (Nat.shiftRight z (slot 16 z j)) fun u =>
      family b g n (vertex j) (packetRing u)) n

theorem decorated_ready (g : ℕ) : ready (decorate g) = true :=
  have ep : 0 < (2:ℕ)^234 := by decide
  have e : matrix (decorate g) = Decode.decode (decorate g) := by
    change ((g % 2^234) + (_ <<< 234)) >>> 234 = _
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ ep,
      Nat.div_eq_of_lt (Nat.mod_lt _ ep),Nat.zero_add,evaluate_eq,Decode.decode]
    simp only [Decode.copies,plain_decorate]
  (ready_eq _).trans (Nat.beq_eq.mpr e)

theorem path_ok (b : Flat) (n q z : ℕ) (ready1 : ready q = true)
    (h : path b n q z = true) : families b n (agenda n q z) = true := by
  simp only [path,use_eq,allBelow_iff] at h
  exact Bool.and_eq_true_iff.mpr ⟨ready1,
    (allBelow_iff _ _).mpr fun j hj =>
    by simpa only [agenda,List.getElem?_map,
      List.getElem?_eq_getElem (show j < (List.range n).length by simpa using hj),
      List.getElem_range, Option.map_some] using h j hj⟩

theorem proof (b : Flat) (n q z : ℕ) (ready1 : ready q = true)
    (h : path b n q z = true) : ∃ r : Row, r.g = q ∧ families b n r = true :=
  ⟨agenda n q z,rfl,path_ok b n q z ready1 h⟩

theorem keyproof (a b : Flat) (n k z : ℕ)
    (h : path b n (a.row k) z = true) : ∃ r : Row, r.g = a.row k ∧ families b n r = true :=
  proof b n (a.row k) z (decorated_ready (a.key k)) h

def Slice (a b : Flat) (n lo hi : ℕ) := ∀ j, lo ≤ j → j < hi →
  ∃ r : Row, r.g = a.row j ∧ families b n r = true

def test (a b : Flat) (n : ℕ) : ℕ → ℕ → List Nat → Bool
  | j,h,[] => Nat.beq j h
  | j,h,z::l => path b n (a.row j) z && test a b n (Nat.succ j) h l

variable {a b : Flat} {n lo hi mid : ℕ}

theorem check {xs} (ok : test a b n lo hi xs = true) : Slice a b n lo hi := by
  induction xs generalizing lo with
  | nil =>
    have e : lo = hi := Nat.beq_eq.mp ok
    exact fun _ _ _ => False.elim (by omega)
  | cons z l ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    exact fun j jl ju => if e : lo = j then
      e ▸ keyproof a b n lo z h
      else ih t j (by omega) ju

theorem Slice.join (h : Slice a b n lo mid) (k : Slice a b n mid hi) : Slice a b n lo hi :=
  fun j jl ju => (lt_or_ge j mid).elim (h j jl) fun e => k j e ju

theorem Slice.full (h : Slice a b n 0 a.size) : Shared n a.list b :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    let ⟨r,f,t⟩ := h j (Nat.zero_le _) (List.mem_range.mp hj)
    ⟨r,f.trans e,t⟩

end T22.Split.Layers.Flat
