import T22.PriceChartGates
import T22.PriceChartSpeed

noncomputable section
namespace T22.Price.Chart.Batch.Rapid
open CAP CAP.Enum Rank.Labels Strong
def rig (q : ℕ) (d : Detail) (j k : Vertex) :=
  if Nat.blt j.val k.val && edge q j k then
    allV fun i => !(face q i j k) ||
      ((!Nat.blt i.val j.val || check false (d.weight q i j k false)) &&
        (Nat.beq (Speed.degree q j) 4 || Nat.beq (Speed.degree q k) 4 ||
         check true (d.weight q i j k true)))
  else true


variable {q : ℕ} {d : Detail}

theorem tested (hq : q < 2^234) (e : allPairs (rig q d) = true) : Ordered d q :=
  fun i j k lt hf w hw hx =>
    have he := (Bool.and_eq_true_iff.mp hf).2
    have r := allPairs_sound e j k
    have g : (Nat.blt j.val k.val && edge q j k) = true :=
      Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr lt,he⟩
    by
      rw [rig,if_pos g] at r
      have t := allV_sound r i
      simp only [hf,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
        Speed.degree_eq hq,Nat.beq_eq] at t
      cases w
      · exact check_ok (t.1.resolve_left (fun x => Bool.false_ne_true (x.symm.trans
          (Nat.blt_eq.mpr (hx rfl)))))
      · exact check_ok (t.2.resolve_left (fun x => x.elim (hw rfl).1 (hw rfl).2))


theorem order {addr : ℕ} (e : d.valid q addr = true) (t : Done rig q d 0 22) : Ordered d q :=
  have hg := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).1).1
  tested ((Nat.blt_eq.mp hg).trans_eq (Nat.one_shiftLeft _)) (completed t)

theorem done {addr : ℕ} (e : d.valid q addr = true) (t : Done rig q d 0 22) :
    Cell.Closed q Cell.start := complete Fit.accurate e (order e t)

end T22.Price.Chart.Batch.Rapid
