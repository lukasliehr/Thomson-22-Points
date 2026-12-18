import T22.MomentMarkBranch
import T22.RefMarkedTransfer

/-! Reassemble all the four-point charges. The full and restricted
terms use the same list of labelled panels on both sides. -/
noncomputable section
namespace T22.Moment.MarkCharge
open T22.Endgame T22.Census
open T22.Moment.QuadCharge (Frame)
open scoped RealInnerProductSpace

def Part4.tickets (f : Part4) (r : Frame) : List Ticket :=
  [((r.i,r.j,r.k),false,f.terms.a), ((r.i,r.j,r.l),false,f.terms.b),
    ((r.i,r.k,r.l),false,f.terms.c), ((r.j,r.k,r.l),false,f.terms.d)] ++
  if f.kind = .split then
    [((r.i,r.j,r.k),true,f.left),((r.i,r.j,r.l),true,f.right)]
  else []

def Panel4.tickets (p : Panel4) : List Ticket := p.frames.flatMap p.part.tickets

def Panel4.checked (s : Row) (c : Condition) (w : ℕ) (p : Panel4) : Bool :=
  p.frames.all fun r =>
    Fits w (graph s) p.part.tags r &&
      (p.part.kind != .inserted ||
        Interval.forced s.mesh c.inserted (Interval.read w r.i r.j).high r.i r.j)

variable {w : ℕ} {s : Row} {Y : Config} {c : Condition}

theorem ticket_bound {p : Panel4} (h : p.checked s c w)
    (hp : Valid p.part) (hs : Marked.Setup Y (graph s) w)
    (hc : Holds (marking s.mesh Y) c) {r : Frame} (hr : r ∈ p.frames) :
    ((p.part.tickets r).map (readTicket w Y)).sum ≤ p.part.units / 2^52 := by
  obtain ⟨hf,hk⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h r hr)
  have hg := geometry hs hf
  have hb : basicValue (vector w Y r) p.part.terms =
      (([((r.i,r.j,r.k),false,p.part.terms.a), ((r.i,r.j,r.l),false,p.part.terms.b),
        ((r.i,r.k,r.l),false,p.part.terms.c), ((r.j,r.k,r.l),false,p.part.terms.d)] : List Ticket).map
        (readTicket w Y)).sum := by
    simp [basicValue,vector,readTicket,add_assoc]
  unfold Valid at hp
  rw [Part4.tickets,List.map_append,List.sum_append,←hb]
  cases e : p.part.kind <;> rw [e] at hp
  · simpa [result,e] using pass_bound hg.full hp
  · by_cases weak : ⟪Y r.i,Y r.j⟫ < 0.475
    · have hh := pass_bound (hg.weak weak) hp.2
      simpa [result,e,readTicket,weak.not_ge,weakValue,vector] using hh
    · have he := le_of_not_gt weak
      simpa [result,e,readTicket,he] using pass_bound (hg.contact he) hp.1
  · have hi := Interval.isInserted hc (p := (Interval.read w r.i r.j).high)
      (i:=r.i) (j:=r.j) (by simpa [e] using hk)
    simpa [result,e] using pass_bound (hg.weak hi) hp

def Panel4.units (p : Panel4) := p.frames.length * p.part.units

theorem panel_bound {p : Panel4} (h : p.checked s c w)
    (hp : Valid p.part) (hs : Marked.Setup Y (graph s) w)
    (hc : Holds (marking s.mesh Y) c) :
    (p.tickets.map (readTicket w Y)).sum ≤ p.units / 2^52 := by
  have aux (l : List Frame) (hl : ∀ r ∈ l, r ∈ p.frames) :
      ((l.flatMap p.part.tickets).map (readTicket w Y)).sum ≤
        l.length * ((p.part.units:ℝ)/2^52) := by
    induction l with
    | nil => simp
    | cons r l ih =>
      have hb := ticket_bound h hp hs hc (hl r List.mem_cons_self)
      have h' := ih (fun a ha => hl _ (List.mem_cons_of_mem r ha))
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (add_le_add hb h').trans_eq (by ring)
  exact (aux p.frames (fun _ e => e)).trans_eq (by simp [Panel4.units,mul_div_assoc])

def debit (l : List Panel4) := (l.map Panel4.units).sum

theorem sum_bound {l : List Panel4} (h : l.all (Panel4.checked s c w))
    (hp : ∀ p ∈ l, Valid p.part) (hs : Marked.Setup Y (graph s) w)
    (hc : Holds (marking s.mesh Y) c) :
    ((l.flatMap Panel4.tickets).map (readTicket w Y)).sum ≤ debit l / 2^52 := by
  unfold debit
  induction l with
  | nil => simp
  | cons r l ih =>
    have ⟨hr,hl⟩ := Bool.and_eq_true_iff.mp h
    have hb := panel_bound hr (hp _ List.mem_cons_self) hs hc
    have h' := ih hl (fun p e => hp _ (List.mem_cons_of_mem r e))
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    exact add_le_add hb h'

theorem total_bound {l : List Panel4} {b : Bank} {p : Plan} {u : ℕ}
    (hp : ∀ f ∈ l, Valid f.part) (h : l.all (Panel4.checked s c w))
    (ht : checked b (l.flatMap Panel4.tickets) p) (hu : debit l = u)
    (hs : Marked.Setup Y (graph s) w) (hc : Holds (marking s.mesh Y) c) :
    (∑ i, ∑ j, ∑ k, Q b w Y i j k) ≤ u / 2^52 :=
  by rw [transfer b _ w Y ht,←hu]; exact sum_bound h hp hs hc

end T22.Moment.MarkCharge
