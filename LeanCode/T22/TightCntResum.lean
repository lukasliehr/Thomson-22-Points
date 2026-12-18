import T22.TightCntForce

/-! Sum the local prices, eliminate angular squares, and use the exact
incidence counts of the given facial map. -/
namespace T22.TightCnt
open T22.DrawingCounts T22.Drawing Rank.TripleSum
noncomputable section
variable {Y : Config}

theorem Data.bonus_eq (D : Data) :
    D.bonus Y = (fun i j k => lift3 Y D.affine i j k + lift3 Y D.fee i j k -
        shares (D.charge Y) i j k) :=
  funext fun i => funext fun j => funext fun k => by
    simp only [Data.bonus,Data.credit,lift3,Data.fee,shares,Data.charge,
      tag_swap Y k j,tag_swap Y j i,tag_swap Y k i]

theorem Data.resum {D : Data} (hp : D.Prepared) (hc : D.Checked)
    (ha : admissible Y) (hs : Stationary Y) (hu : Cap Y) (hd : Degrees Y)
    (hmax : ∀ i, degree Y i ≤ D.maxval) (hl : EdgeCommon Y)
    {s : DrawingStats Y} (h : Multiplicity Y s.edges s.triangles (wedges Y)) :
    D.row.summed s :=
  have hag := Data.Inputs.aggregate (D := D) ⟨hp,ha,hu⟩ hs hc
  have ht := D.tax_nonneg Y hd hmax hl
  by
    rw [D.bonus_eq,triple_sub,triples_add,D.affine_total h,D.fee_total h] at hag
    unfold DrawingCounts.Row.summed
    simp only [Data.c,Data.a,Data.b,Data.g,Data.d,Data.l₀,Data.l₁,Data.l₂,Data.l₃] at hag
    linarith only [hag,ht]

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
  {M : Map E F}

theorem multiplicities (h : Contacts Y M) (hd : Degrees Y) (K : Fan M) (fac : Facial Y M) :
    Multiplicity Y (stats h hd K).edges (stats h hd K).triangles (wedges Y) :=
  ⟨edge_total Y _ (stats h hd K).twice, wedge_total hd, triangle_total h hd fac⟩

theorem Data.sum_on_map {D : Data} (hp : D.Prepared) (hc : D.Checked)
    (ha : admissible Y) (hs : Stationary Y) (hu : Cap Y)
    (h : Contacts Y M) (hd : Degrees Y) (K : Fan M) (fac : Facial Y M)
    (hmax : ∀ i, degree Y i ≤ D.maxval) : D.row.summed (stats h hd K) :=
  Data.resum hp hc ha hs hu hd hmax (faces_limit h fac) (multiplicities h hd K fac)

end
end T22.TightCnt
#print axioms T22.TightCnt.Data.sum_on_map
