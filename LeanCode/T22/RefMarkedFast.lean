import T22.RefMarkedIndex

/-! Link the sparse directory reconstruction to the full marked sum.
No positivity or order assumption is imposed on the ticket payloads. -/

noncomputable section
namespace T22.Moment.MarkCharge.Fast
open Finset CAP Route Labelled

theorem split_Q (b : Bank) (w : ℕ) (Y : Config) (i j k : Label) :
    Q b w Y i j k =
      ∑ p : Fin 4, if sorted ((i,j,k),p) then value b w Y ((i,j,k),p) else 0 := by
  rw [row]
  by_cases h : i < j ∧ j < k
  · simp [entries,sorted,h,Fin.sum_univ_four,add_assoc]
  · simp [entries,sorted,h]

theorem sparse_eq (b : Bank) (w : ℕ) (Y : Config) (l : List Key)
    (h : certifies b l = true) :
    (∑ i, ∑ j, ∑ k, Q b w Y i j k) = (l.map (value b w Y)).sum :=
  let ⟨hn,hs,hv⟩ := certify_support b l h
  let f := fun q : Key => if sorted q then value b w Y q else 0
  calc
    _ = ∑ q : Key, f q := by simp only [Fintype.sum_prod_type,split_Q,f]
    _ = ∑ q ∈ l.toFinset, f q :=
      (sum_subset (subset_univ _) (fun q _ hm => by
        simp [f, Route.zero b w Y q (hv q (fun h => hm (List.mem_toFinset.mpr h)))] )).symm
    _ = _ := by
      rw [← List.sum_toFinset _ hn]
      exact sum_congr rfl fun q hq => if_pos (hs q (List.mem_toFinset.mp hq))

def checked (b : Bank) (tickets : List Ticket) (plan : Plan) : Bool :=
  plan.all (valid b tickets) &&
    covers tickets.length (plan.flatMap indices) &&
    certifies b (plan.map Prod.fst)

theorem transfer (b : Bank) (tickets : List Ticket) (w : ℕ) (Y : Config)
    {plan : Plan} (h : checked b tickets plan = true) :
    (∑ i, ∑ j, ∑ k, Q b w Y i j k) = (tickets.map (readTicket w Y)).sum :=
  let ⟨h₀,hk⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hr,hp⟩ := Bool.and_eq_true_iff.mp h₀
  let f := fun n => readTicket w Y (get tickets n)
  calc
    _ = ((plan.map Prod.fst).map (value b w Y)).sum := sparse_eq b w Y _ hk
    _ = (plan.map fun r => ((indices r).map f).sum).sum :=
      by rw [List.map_map]
         exact congrArg List.sum (List.map_congr_left (fun r hm => row_ok b tickets w Y (List.all_eq_true.mp hr r hm)))
    _ = ((plan.flatMap indices).map f).sum := (QuadCharge.Transfer.flat _ _ _).symm
    _ = ((List.range tickets.length).map f).sum := ((covers_perm hp).map f).sum_eq
    _ = (((List.range tickets.length).map (get tickets)).map (readTicket w Y)).sum :=
      by rw [List.map_map]; rfl
    _ = _ := by rw [original tickets]

end T22.Moment.MarkCharge.Fast
