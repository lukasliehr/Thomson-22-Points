import T22.SplitPreserve

/-! From the connected contact graph back to the octahedron. The contraction
argument is adapted from T17.ContractReduce. Source connectivity is carried
along the actual completion in the twenty-two point proof. -/
noncomputable section
open T22.Drawing T22.DrawingCounts Finset
open scoped Classical
namespace T22.Split.Layers
theorem reduce_mesh (n : ℕ) : ∀ G : AdjTable, Mesh G →
    Linked G (support G) → Separates G →
    (support G).card = n+6 →
    (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card →
    Stack (n+6) G := by
  induction n with
  | zero => exact fun _ m _ _ hn hw => .oct (Base.identify (Base.six_of_sum m hn hw))
  | succ n ih =>
    intro G m hc hs hn hw
    exact
      let ⟨u,v,a,b,c⟩ := m.contract hc hs (by omega) hw
      have hv : v ∈ support G := mem_support.mpr ⟨_,m.rev c.edge⟩
      have ne : (support (merge G u v)).card = n + 6 := by
        rw [c.merge_support,card_erase_of_mem hv,hn]
        omega
      Stack.contract c ne (ih _ (c.merge_mesh m) (c.merge_conn hc) (c.merge_separates m hs)
        ne (c.weight hw))


theorem connected_reduction {T : Atlas} {q : ℕ} (he : Eligible T q)
    (hconn : Linked (relation T) (support (relation T))) : Stack 22 (relation T) :=
    have s := relation_support he.sphere.toRegular
    have size : (support (relation T)).card = 16 + 6 := by rw [s];decide
    have e : (∑ i ∈ support (relation T), (hood (relation T) i).card) + 12 =
        6 * (support (relation T)).card := by
      rw [s]
      exact (congrArg (· + 12) ((sum_congr rfl (fun i _ =>
        congrArg Finset.card (relation_hood T i))).trans he.darts)).trans
          (by decide : 120 + 12 = 6 * (univ : Finset Label).card)
    reduce_mesh 16 _ (relation_mesh he.sphere.toRegular he.tri) hconn
      (sphere_separation he.sphere he.tri) size e

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F}

theorem connected_completion (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) {T : Atlas} (ht : T.Regular) {k : ℕ}
    (path : T.Reverse h.atlas k) : Linked (relation T) (support (relation T)) := by
  rw [relation_support ht]
  intro P cl x _ px y _
  have ind (i j) (e : Reach Y i j) : P i → P j := by
    induction e with
    | refl => exact id
    | tail _ e ih =>
      exact fun p => cl _ _ (Finset.mem_univ _) (Finset.mem_univ _)
        (relation_edge.mpr (path.mono e)) (ih p)
  exact ind x y (reduced_connected h hd K hr x y) px


end T22.Split.Layers
namespace T22.Split
open Layers
theorem completed_budget {Y : Config} (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) (tests : Tests Y) (geom : Geometry Y) :
    ∃ (q : ℕ) (T : Atlas), Eligible T q ∧ Certified Y T q ∧ Budget Y T ∧ Stack 22 (relation T) :=
  have c := tests ha hs hu
  have hd := valid_degrees c.poles hu
  have ⟨a⟩ := geom ha c.gaps hd c.noncrossing (c.cover hu) (clear ha c.gaps) (thin ha c.gaps)
  have sec : Sectors a.h.atlas := ⟨fun i e => le_trans (by decide : 2 ≤ 3) (a.six i e),c.seven a.h a.fac⟩
  have hr := DrawingCounts.reduce hd _ hu (c.counts a.h hd a.K a.fac) (a.h.edge_common a.fac)
  have reg := a.h.regular hd a.K hr a.fac
  have ⟨T,_,r,st⟩ := a.h.supported_completion hd a.K hr a.fac (a.diagonal hd hr)
  ⟨code T,T,r.eligible reg hd sec hr.maxDefect,r.certify st a.heights ha reg hd sec c.gaps,a.budget r hd hr sec,
    connected_reduction (r.eligible reg hd sec hr.maxDefect) (connected_completion a.h hd a.K hr r.sphere.toRegular r.path)⟩


end T22.Split

#print axioms T22.Split.completed_budget
