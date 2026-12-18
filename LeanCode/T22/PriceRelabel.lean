import T22.PriceFan
import T22.FaceSigned

/-! The orientation of every triangle is retained after a simultaneous
relabeling of the configuration and all mesh data. -/
noncomputable section
namespace T22.Price
open FaceDraw Rank.Labels Strong Drawing
open scoped RealInnerProductSpace

variable {Y : Config} {q g : ℕ} {T : Atlas} {σ : Equiv.Perm Vertex}
variable {i j k m : Vertex}

theorem read_edge (he : Eligible T q) (h : Census.Iso q g σ) (i j : Vertex) :
    edge g i j = true ↔ T.edge (σ i) (σ j) :=
  (congrArg (· = true) (h i j)).to_iff.trans (he.encode _ _)

theorem sides (he : Eligible T q) (h : Census.Iso q g σ) (hf : face g i j k = true) :
    T.Tri (σ i) (σ j) (σ k) ∨ T.Tri (σ j) (σ i) (σ k) :=
  let ⟨a,b⟩ := Bool.and_eq_true_iff.mp hf
  let ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  (he.sphere.clique _ _ _ ((read_edge he h i j).mp c) ((read_edge he h j k).mp b)
    (he.sphere.rev ((read_edge he h i k).mp d))).imp id (fun e => e.rot)

theorem neg_side (hs : Signed Y T) (t : T.Tri (σ j) (σ i) (σ k)) :
    vol (Y (σ i)) (Y (σ j)) (Y (σ k)) < 0 :=
  (vol_swap _ _ _).trans_lt (neg_neg_of_pos (hs.orient t.rot))

theorem fan (he : Eligible T q) (hs : Signed Y T) (h : Census.Iso q g σ) :
    Fan (Y ∘ σ) g where
  proper a := (sides he h a).elim (fun t => (hs.orient t).ne') (fun t => (neg_side hs t).ne)
  opposite a b ne :=
    (sides he h a).elim
      (fun u => (sides he h b).elim
        (fun t => (ne (σ.injective (u.a.next.symm.trans t.a.next))).elim)
        (fun t => mul_neg_of_pos_of_neg (hs.orient u) (neg_side hs t)))
      (fun u => (sides he h b).elim
        (fun t => mul_neg_of_neg_of_pos (neg_side hs u) (hs.orient t))
        (fun t => (ne (σ.injective (u.a.next.symm.trans t.a.next))).elim))
  sector a b hv p r :=
    (sides he h a).elim
      (fun t => hs.sector t ((read_edge he h _ _).mp b) p r)
      (fun t => (neg_side hs t).not_gt hv)

end T22.Price
