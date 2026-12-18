import T22.SplitFanCheck

/-! A family witness avoids emitting the link, all cyclic splits and all
their permutation tickets. Checking it against the exact input pivot
prevents reusing a discarded branch under an incompatible parent. -/
noncomputable section
namespace T22.Split.Layers
open CAP.Enum T22.Rank.Labels Finset

variable {H : AdjTable} {u v a b : Vertex} {n q : ℕ}

namespace Contractible
variable (h : Contractible H u v a b)
include h
theorem selected_live (best : Best H u v) (hn : n < 22) (size : (support (merge H u v)).card = n)
    (e : Same (T22.Rank.Labels.edge q) (merge H u v)) (hq : Prefix n q) : 
    ∃ (i u v : Vertex) (C : Vertex → Bool), i.val < n ∧ ¬Shortcut (T22.Rank.Labels.edge q) i ∧
       ActiveCut (T22.Rank.Labels.edge q) i u v C ∧
       ∀ c, Witnesses H i (vertex n) (detached (T22.Rank.Labels.edge q) n i u v C c) := by
  obtain ⟨p,fresh,ep⟩ := hq.rename hn e size h.merged_sym merged_deleted
  have c := h.rename p
  have t : T22.Rank.Labels.edge q = merge (pull H p) (p.symm u) (p.symm v) := by
    rw [← pull_merge]
    exact funext fun i => funext fun j => ep i j
  have hv : (p.symm v).val = n :=
    have heq : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    by rw [heq]; exact Nat.mod_eq_of_lt hn
  have hl : (p.symm u).val < n := by
    rw [← hq.positions hn size ep, p.apply_symm_apply]
    exact mem_support.mpr ⟨a,h.mark_a⟩
  refine ⟨p.symm u,p.symm a,p.symm b,(pull H p) (p.symm v),hl,?_,?_,fun k => ?_⟩
  · exact fun t => h.no_shortcut best (by simpa only [p.apply_symm_apply] using t.rename (p := p) (H := merge H u v) ep)
  · rw [t]; exact c.active
  · rw [t]

    let r := exchange (p.symm u) (p.symm v) k
    have hr : ∀ i j, detached (merge (pull H p) (p.symm u) (p.symm v)) n
        (p.symm u) (p.symm a) (p.symm b) ((pull H p) (p.symm v)) k i j =
        H (p (r i)) (p (r j)) := c.positions hv k
    refine ⟨⟨r.trans p,hr⟩,Best.move (p := r.trans p) hr ?_⟩
    have ev : vertex n = p.symm v := by rw [← fresh,p.symm_apply_apply]
    cases k <;> simp only [ev,r,exchange,Equiv.trans_apply,if_false,if_true,
      Bool.false_eq_true,Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.refl_apply,
      p.apply_symm_apply] <;> first | exact best | exact best.swap


end Contractible

variable {row : Row} {b : Bank} {i : Vertex}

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

variable {R : Ring}
theorem selected_choice {C : Vertex → Bool} (hn : n < 22)
    (cut : ActiveCut (T22.Rank.Labels.edge q) i u v C)
    (graphs : ∀ c, Witnesses H i (vertex n) (detached (T22.Rank.Labels.edge q) n i u v C c))
    (hc : cycles q n i R = true) :
    ∃ s r, s+2 ≤ r ∧ r < R.d ∧ ¬(s=0 ∧ r+1=R.d) ∧ Witnesses H i (vertex n) (newEdge q n i R s r) :=
  have a := (Bool.and_eq_true_iff.mp hc).1
  have t := (Bool.and_eq_true_iff.mp a).1
  have hcard := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp t).2
  let p := R.order.perm (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1
  have link : Link (T22.Rank.Labels.edge q) i R.d p :=
    ⟨hcard.trans hn, fun j => (congrArg (· = true)
      (eq_of_beq (allV_sound (Bool.and_eq_true_iff.mp a).2 j))).to_iff.trans Nat.blt_eq.to_iff,
      (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp hc).2⟩
  preserve_cut (R := R) link (fun _ => rfl) cut graphs


theorem PrefCovers.families {l : List Graph} (hn : 6 ≤ n ∧ n < 22) (h : PrefCovers n l)
    (hg : b.good = true) (hl : b.layouts = true) (ok : Shared n l b) :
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
    obtain ⟨t,ht,hs⟩ := branch_sound hg hl (family_layout y) hn.2 hi hc hp a d best
      (scan_sound check a d k)
    exact ⟨t,ht,transfer hs same⟩

end T22.Split.Layers

#print axioms T22.Split.Layers.PrefCovers.families
