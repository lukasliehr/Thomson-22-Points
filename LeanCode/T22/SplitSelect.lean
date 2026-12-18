import T22.SplitBook
import T22.SplitClosure

/-! Priority-aware version of the split reduction. Endpoint exchanges
and link reversals preserve the priority of the contraction. -/
noncomputable section
open T22.Drawing Finset T22.Rank.Labels CAP.Enum
open scoped Classical
namespace T22.Split.Layers
theorem preferred_mesh (n : ℕ) : ∀ G : AdjTable, Mesh G →
    Linked G (support G) → Separates G →
    (support G).card = n+6 →
    (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card →
    Preferred (n+6) G := by
  induction n with
  | zero => exact fun _ m _ _ hn hw => .oct (Base.identify (Base.six_of_sum m hn hw))
  | succ n ih =>
    intro G m hc hs hn hw
    exact
      let ⟨u,v,a,b,c,t⟩ := m.minimal hc hs (by omega) hw
      have hv : v ∈ support G := mem_support.mpr ⟨_,m.rev c.edge⟩
      have ne : (support (merge G u v)).card = n + 6 := by
        rw [c.merge_support,card_erase_of_mem hv,hn]
        omega
      Preferred.contract c t ne (ih _ (c.merge_mesh m) (c.merge_conn hc) (c.merge_separates m hs)
        ne (c.weight hw))


theorem prefer {T : Atlas} {q : ℕ} (he : Eligible T q)
    (hconn : Linked (relation T) (support (relation T))) : Preferred 22 (relation T) :=
    have s := relation_support he.sphere.toRegular
    have size : (support (relation T)).card = 16 + 6 := by rw [s];decide
    have e : (∑ i ∈ support (relation T), (hood (relation T) i).card) + 12 =
        6 * (support (relation T)).card := by
      rw [s]
      exact (congrArg (· + 12) ((sum_congr rfl (fun i _ =>
        congrArg Finset.card (relation_hood T i))).trans he.darts)).trans
          (by decide : 120 + 12 = 6 * (univ : Finset Label).card)
    preferred_mesh 16 _ (relation_mesh he.sphere.toRegular he.tri) hconn
      (sphere_separation he.sphere he.tri) size e


def Witnesses (H : AdjTable) (i j : Vertex) (G : AdjTable) :=
  Same G H ∧ Best G i j

def Selected (q n : ℕ) (H : AdjTable) :=
  ∃ (i u v : Vertex) (C : Vertex → Bool), i.val < n ∧ ActiveCut (edge q) i u v C ∧
    ∀ c, Witnesses H i (vertex n) (detached (edge q) n i u v C c)

namespace Contractible
variable {H : AdjTable} {u v a b : Vertex} {n q : ℕ}
variable (h : Contractible H u v a b)
include h

theorem positions (hv : v.val = n) (c : Bool) :
    ∀ i j, detached (merge H u v) n u a b (H v) c i j = H (exchange u v c i) (exchange u v c j) := by
  intro i j
  unfold detached
  dsimp only
  have eq (z : Vertex) : (z.val == n) = true ↔ z = v := by
    rw [beq_iff_eq,← hv]; exact Fin.val_inj
  by_cases iv : i = v
  · rw [if_pos ((eq i).mpr iv),iv]
    exact h.near _ _
  rw [if_neg (mt (eq i).mp iv)]
  by_cases jv : j = v
  · rw [if_pos ((eq j).mpr jv),jv,h.sym]
    exact h.near _ _
  rw [if_neg (mt (eq j).mp jv)]
  by_cases iu : i = u
  · subst i
    by_cases ju : j = u
    · subst j; simp [merge,h.loop]
    simpa [show (j == u) = false by simp [ju]] using h.stays j jv c
  by_cases ju : j = u
  · subst j
    rw [h.merged_sym,h.sym]
    simpa [show (i == u) = false by simp [iu]] using h.stays i iv c
  rw [(h.outside iu iv).2,(h.outside ju jv).2]
  by_cases ij : i = j
  · subst j; simp [merge,h.loop]
  simp [merge,iv,jv,iu,ju,ij]

theorem selected (best : Best H u v) (hn : n < 22) (size : (support (merge H u v)).card = n)
    (e : Same (T22.Rank.Labels.edge q) (merge H u v)) (hq : Prefix n q) : Selected q n H := by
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
  refine ⟨p.symm u,p.symm a,p.symm b,(pull H p) (p.symm v),hl,?_,fun k => ?_⟩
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
end T22.Split.Layers
