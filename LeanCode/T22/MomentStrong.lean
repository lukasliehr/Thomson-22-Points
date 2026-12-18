import T22.MomentSolid
import T22.MomentExplicit
import T22.LocalStrongDomain
import T22.LocalStrongFaces

/-! Exceptional all-contact test. The graph6 identity changes labels
only in the statement. The single .qx applies an order-two average.
There is no charge for requiring a nonempty insertion set. -/
noncomputable section
namespace T22.Moment.Solid
open Endgame Census T22.Moment.Interval

theorem stable_map : Stable .r264 all perm264_1 :=
  ⟨perm264_1_ok, Indexed.correct perm264_1_stamps (by unfold Indexed; decide +kernel)⟩

def members := twice stable_map

variable {Y : Config}

theorem full_marks (f : Full Y (graph .r264)) : Holds (marking mesh264 Y) all :=
  ⟨fun _ h => (List.not_mem_nil h).elim,
    fun i h =>
      have hi := List.mem_range.mp h
      have p : i < mesh264.edges.length := hi
      have hm : mesh264.atEdge i ∈ mesh264.edges := (edge_at p).symm ▸ List.getElem_mem p
      have he := (matches_row .r264 _ _).mpr (Or.inl hm)
      Bool.eq_false_iff.mpr fun a => ((marking_edge Y p).mp a).not_ge (f _ _ he),
    Nat.zero_le _⟩

abbrev Data := Prescription.Data

def sheet (d : Data) : Sheet where
  samples := members.samples
  degree := 19
  spans := span word
  blocks := d.blocks
  p := 0
  q := 0
  priceScale := 52
  terms := d.terms
  constant := d.constant
  residual := d.residual

def cost (d : Data) (Y : Config) :=
  members.samples.avg fun k =>
    let Z := Y ∘ members.samples.order k
    Transform.total word 19 Z - charge d.blocks Z

theorem budget_eq (d : Data) (Y : Config) : (sheet d).budget Y = cost d Y :=
  congrArg members.samples.avg (funext fun i =>
    congrArg (· - charge d.blocks (Y ∘ members.samples.order i))
      (Transform.exact_total _ _ (by decide : 19 < 20) _))

structure Identity (d : Data) (Y : Config) : Prop where
  axes : ∀ i k, (d.terms i).event (Y ∘ members.samples.order k) →
    ∀ a ∈ (d.terms i).axes, a.Fits (Y ∘ members.samples.order k)
  localizers : ∀ k, ∀ B ∈ d.blocks, 0 ≤ B.weight (Y ∘ members.samples.order k)
  expansion : cost d Y =
    d.constant + dot d.residual ((sheet d).moment Y) 1 receipt.parts

def Certificate : Prop :=
  ∃ d : Data, Valid receipt (sheet d) ∧ ∀ Y,
    State Y (strong.row 2) → Price.Compatible Y (strong.row 2) →
    Full Y (strong.row 2) → Packed.Bern.Nonedges Y (strong.row 2) →
    Strong.Angles (strong.row 2) Y → Identity d Y

theorem model {d : Data} (hs : State Y (graph .r264)) (hg : Drawing.Gaps Y)
    (hf : Full Y (graph .r264)) (h : Identity d Y) :
    Model all (marking mesh264 Y) receipt (sheet d) Y :=
  ⟨fun k =>
    let ⟨hi,hm⟩ := members.stable k
    certified (relabel_state hs hi) (transported_gaps hg _) (hm.pull (full_marks hf)) domains,
   h.axes,h.localizers,
   by simpa only [sheet,penalty,Nat.cast_zero,zero_mul,add_zero,zero_div,sub_zero]
     using (budget_eq d Y).trans h.expansion⟩

theorem exclude (h : Certificate) (Y : Config) (hs : State Y (strong.row 2))
    (hb : Price.Compatible Y (strong.row 2)) (hf : Full Y (strong.row 2))
    (hn : Packed.Bern.Nonedges Y (strong.row 2)) (ha : Strong.Angles (strong.row 2) Y) :
    185.28753615 < energy Y :=
  let ⟨_,hv,he⟩ := h
  have hq : Full Y (graph .r264) := same ▸ hf
  comparison verify hv hs.minimal.1 (full_marks hq)
    (model (same ▸ hs) hb.gaps hq (he Y hs hb hf hn ha))

end T22.Moment.Solid
