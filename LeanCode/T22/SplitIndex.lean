import T22.SplitSkip
noncomputable section
open CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

/-- Prove both the weight and the lookup invariant at a node without
traversing any previously checked subtree. -/
structure Indexed (b : Bank) (k : ℕ) : Prop where
  count : b.count = k
  valid : b.good = true
  flags : layouts b = true

theorem Indexed.branch {a b : Bank} {i j k : ℕ} (x : Indexed a i)
    (y : Indexed b j) (e : i + j = k) : Indexed (.branch i a b) k :=
  ⟨show a.count + b.count = k from (congrArg₂ (· + ·) x.count y.count).trans e,
   Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
     ⟨Nat.beq_eq.mpr x.count.symm,x.valid⟩,y.valid⟩,Bool.and_eq_true_iff.mpr ⟨x.flags,y.flags⟩⟩

theorem Indexed.leaf {b : Bank} {k : ℕ} 
    (h : (Nat.beq b.count k && b.good && layouts b) = true) : Indexed b k :=
  let ⟨a,f⟩ := Bool.and_eq_true_iff.mp h
  let ⟨u,v⟩ := Bool.and_eq_true_iff.mp a
  ⟨Nat.beq_eq.mp u,v,f⟩

end T22.Split.Layers
