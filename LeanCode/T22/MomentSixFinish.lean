import T22.MomentSixAll
import T22.MomentSixVerify
import T22.RefSixTransfer

/-! Doubled-energy transfer budget for the exceptional all-contact row. -/
namespace T22.Moment.QuadCharge

private theorem sum_bound {Y : Config} (hy : Assumptions Y)
    (l : List Panel) (hl : ∀ p ∈ l, p ∈ panels) :
    (l.map (fun p => (p.tickets.map (readTicket Y)).sum)).sum ≤ l.length * (6/10000000 : ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have hb := verified_panel hy p (List.all_eq_true.mp all_frames p hp) (all_verified p hp)
    have hr := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (add_le_add hb hr).trans_eq (by ring)

theorem total_bound {Y : Config} (hs : Census.State Y (Census.strong.row 2))
    (hb : Price.Compatible Y (Census.strong.row 2)) (hf : Census.Full Y (Census.strong.row 2))
    (hn : Packed.Bern.Nonedges Y (Census.strong.row 2)) (hv : Drawing.Numerical Y) :
    (∑ i, ∑ j, ∑ k, Q Y i j k) ≤ 20/10^6 := by
  rw [total_eq,Transfer.flat]
  refine (sum_bound ⟨hs,hb,hf,hn,hv⟩ panels (fun _ h => h)).trans ?_
  rw [show panels.length = 33 by decide]
  norm_num

end T22.Moment.QuadCharge
