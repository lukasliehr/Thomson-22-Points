import T22.RefMarkedKeys

noncomputable section
namespace T22.Moment.MarkCharge
open Labelled Labelled.Factory
namespace Route

abbrev Row := Key × List Part

def coeff (l : List Ticket) (p : List Part) (n : Fin 35) :=
  (p.map (fun a => moved l a n)).sum

def valid (b : Bank) (l : List Ticket) (r : Row) : Bool :=
  r.2.all (fun a => decide (assigned l r.1 a)) &&
    decide (∀ n : Fin 35, signed 64 (slotWord b r.1) n.val = coeff l r.2 n)

def indices (r : Row) : List ℕ := r.2.map Prod.snd

def get (l : List Ticket) (n : ℕ) := l.getD n ((0,0,0),false,0)

theorem read_coeff (l : List Ticket) (w : ℕ) (Y : Config) (t : Triple) :
    ∀ p, ((p.map fun a => read w Y t (moved l a))).sum = read w Y t (coeff l p)
  | [] => by simp [read,coeff]
  | a::p => by
    have ih := read_coeff l w Y t p
    simpa only [List.map_cons,List.sum_cons,read,coeff,Int.cast_add,add_div,add_mul,
      Finset.sum_add_distrib] using congrArg (read w Y t (moved l a) + ·) ih

open scoped Classical in
theorem gates (Y : Config) (q : Key) (p : List Part) (f : Part → ℝ) :
    (p.map (fun a => gate Y q (f a))).sum = gate Y q (p.map f).sum :=
  if h : on Y q then by simp only [gate,if_pos h]
  else by simp [gate,h]

theorem row_ok (b : Bank) (l : List Ticket) (w : ℕ) (Y : Config) {r : Row} (h : valid b l r = true) :
    value b w Y r.1 = ((indices r).map (fun n => readTicket w Y (get l n))).sum :=
  let ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  have e : (fun n : Fin 35 => signed 64 (slotWord b r.1) n.val) = coeff l r.2 :=
    funext (of_decide_eq_true hb)
  calc
    _ = gate Y r.1 (read w Y r.1.1 (coeff l r.2)) := by rw [value,read_eq,e]
    _ = (r.2.map (fun a => gate Y r.1 (read w Y r.1.1 (moved l a)))).sum :=
      by rw [gates,read_coeff]
    _ = _ := by
      rw [indices,List.map_map]
      exact congrArg List.sum (List.map_congr_left (fun a h => (assigned_value l w Y
        (of_decide_eq_true (List.all_eq_true.mp ha a h))).symm))

theorem original (l : List Ticket) :
    (List.range l.length).map (get l) = l :=
  List.ext_getElem (by simp) (fun i h hi =>
    by simp only [List.getElem_map,List.getElem_range,get,List.getD_eq_getElem?_getD,
         List.getElem?_eq_getElem hi,Option.getD_some])

end Route
open Route

def checked (b : Bank) (tickets : List Ticket) (plan : Plan) : Bool :=
  plan.all (valid b tickets) &&
    decide ((plan.flatMap indices).Perm (List.range tickets.length)) &&
    decide ((plan.map Prod.fst).filter (keep b) = keys.filter (keep b))

theorem transfer (b : Bank) (tickets : List Ticket) (w : ℕ) (Y : Config)
    {plan : Plan} (h : checked b tickets plan = true) :
    (∑ i, ∑ j, ∑ k, Q b w Y i j k) = (tickets.map (readTicket w Y)).sum :=
  let ⟨h₀,hk⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hr,hp⟩ := Bool.and_eq_true_iff.mp h₀
  have hperm : (plan.flatMap indices).Perm (List.range tickets.length) :=
    of_decide_eq_true hp
  have hkeys : (plan.map Prod.fst).filter (keep b) = keys.filter (keep b) :=
    of_decide_eq_true hk
  let f := fun n => readTicket w Y (get tickets n)
  calc
    _ = ((plan.map Prod.fst).map (value b w Y)).sum :=
      by rw [Route.total,← filtered,← hkeys,filtered]
    _ = (plan.map fun r => ((indices r).map f).sum).sum :=
      by rw [List.map_map]
         exact congrArg List.sum (List.map_congr_left (fun r hm => row_ok b tickets w Y (List.all_eq_true.mp hr r hm)))
    _ = ((plan.flatMap indices).map f).sum := (QuadCharge.Transfer.flat _ _ _).symm
    _ = ((List.range tickets.length).map f).sum := (hperm.map f).sum_eq
    _ = (((List.range tickets.length).map (get tickets)).map (readTicket w Y)).sum :=
      by rw [List.map_map]; rfl
    _ = _ := by rw [original tickets]

end T22.Moment.MarkCharge
