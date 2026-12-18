import T22.LocalTensor

/-! Interface between the local certificate and the analytic proof.
The first two matrices are the preconditioned quadratic forms minus the
identity. The cubic slices are in the preconditioned variables in their
last two indices, so their Frobenius products are the traces in the paper. -/
namespace T22.Local
noncomputable section
open Matrix
open scoped Matrix RealInnerProductSpace

structure Witness where
  B₀ : Mat 22
  A₀ : Mat 22
  B₁ : Mat 66
  A₁ : Mat 66
  C : Fin 66 → Mat 66
  w : Vec 66

structure Valid (X : Config) (a : Witness) : Prop where
  radial : Precondition (fun v => quadratic X (liftRadial X v)) a.B₀ a.A₀
  projected : Precondition (fun v => modified X (inflate v)) a.B₁ a.A₁
  tensor : ∀ z, corrected X (inflate (a.B₁ *ᵥ z)) = form (combine a.C (a.B₁ *ᵥ z)) z
  weights : ∀ i, 0 < a.w i
  traces : RowBound a.C a.w

def Certificate (X : Config) : Prop := ∃ a, Valid X a

variable {X : Config}

theorem radial_nonneg (hc : Certificate X) (v : Vec 22) : 0 ≤ quadratic X (liftRadial X v) :=
  let ⟨_, ha⟩ := hc
  let ⟨z,_,hz⟩ := ha.radial.exists_preimage v
  (square_nonneg z).trans hz

theorem modified_cubic (hc : Certificate X) (d : Config) (hr : sizeSq d ≤ (29/1000)^2) :
    0 ≤ modified X d + corrected X d :=
  let ⟨a, ha⟩ := hc
  let ⟨z, hz, hq⟩ := ha.projected.exists_preimage (flat d)
  have hx : square (a.B₁ *ᵥ z) ≤ (29/1000)^2 :=
    ((congrArg square hz).trans (flat_size d)).trans_le hr
  have hb := (abs_le.mp (cubic_control a.C ha.weights ha.traces _ z hx)).1
  have hi : inflate (a.B₁ *ᵥ z) = d := (congrArg inflate hz).trans (inflate_flat d)
  have he : corrected X d = form (combine a.C (a.B₁ *ᵥ z)) z :=
    (congrArg (corrected X) hi.symm).trans (ha.tensor z)
  have hk : square z ≤ modified X d := hq.trans_eq (congrArg (modified X) (inflate_flat d))
  by linarith only [hk, he, hb, square_nonneg z]

end
end T22.Local
