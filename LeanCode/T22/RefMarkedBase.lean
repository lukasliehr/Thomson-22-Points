import T22.RefSixTransfer
import T22.MomentMarkedAdjust

/-! Transport marked quartic contributions in the normalized full
coordinates. Slot zero is unconditional. Slots 1,2,3 are activated by
the weak status of the corresponding edge of the sorted triple. -/
noncomputable section
namespace T22.Moment.MarkCharge
open Finset Labelled Labelled.Factory
open scoped RealInnerProductSpace

abbrev Key := Triple × Fin 4
abbrev Part := Fin 6 × ℕ
abbrev Plan := List (Key × List Part)

namespace Route
open QuadCharge.Transfer (order orient ix perm)

def mon (w : ℕ) (Y : Config) (t : Triple) (n : ℕ) : ℝ :=
  let ⟨i,j,k⟩ := t
  coord w Y i j ^ (exp n).1 * coord w Y i k ^ (exp n).2.1 * coord w Y j k ^ (exp n).2.2

theorem mon_eq (w : ℕ) (Y : Config) (o : Fin 6) (t : Triple) (n : Fin 35) :
    mon w Y (order o t) (ix o n).val = mon w Y t n.val :=
  by obtain ⟨i,j,k⟩ := t
     unfold mon exp
     rw [QuadCharge.Transfer.checked_exp]
     fin_cases o <;> simp [order,orient,coord_swap,mul_assoc,mul_left_comm,mul_comm]

def kind (o : Fin 6) (weak : Bool) : Fin 4 :=
  if weak then ![1,2,1,3,2,3] o else 0

def on (Y : Config) (q : Key) : Prop :=
  let ⟨⟨i,j,k⟩,p⟩ := q
  ![True,active Y i j k 0,active Y i j k 1,active Y i j k 2] p

open scoped Classical in
def gate (Y : Config) (q : Key) (v : ℝ) := if on Y q then v else 0

def slotWord (b : Bank) (q : Key) : ℕ :=
  let ⟨⟨i,j,k⟩,p⟩ := q
  ![adjust b i j k,weakAdjust b i j k 0,weakAdjust b i j k 1,weakAdjust b i j k 2] p

def read (w : ℕ) (Y : Config) (t : Triple) (f : Fin 35 → ℤ) : ℝ :=
  ∑ n, (f n : ℝ) / 2^48 * mon w Y t n.val

def evalWord (w : ℕ) (Y : Config) (t : Triple) (v : ℕ) :=
  val3 v (coord w Y t.1 t.2.1) (coord w Y t.1 t.2.2) (coord w Y t.2.1 t.2.2)

def value (b : Bank) (w : ℕ) (Y : Config) (q : Key) :=
  gate Y q (evalWord w Y q.1 (slotWord b q))

theorem read_eq (w : ℕ) (Y : Config) (t : Triple) (v : ℕ) :
    evalWord w Y t v = read w Y t (fun n => signed 64 v n.val) :=
  have he := (Fin.sum_univ_eq_sum_range
    (fun n => (signed 64 v n : ℝ)/2^48 * mon w Y t n) 35).symm
  by simpa only [evalWord,val3,mon,mul_assoc,read] using! he

theorem eval_move (w : ℕ) (Y : Config) (t : Triple) (o : Fin 6) (v : ℕ) :
    evalWord w Y (order o t) v =
      read w Y t (fun n => signed 64 v (ix o n).val) :=
  (read_eq w Y (order o t) v).trans <|
    ((Equiv.sum_comp (perm o) (fun n => (signed 64 v n.val : ℝ) / 2^48 *
      mon w Y (order o t) n.val)).symm.trans
      (sum_congr rfl fun n _ => congrArg ((signed 64 v (ix o n).val : ℝ)/2^48 * ·) (mon_eq w Y o t n)))

theorem ticket_gate (w : ℕ) (Y : Config) (t : Triple) (o : Fin 6) (v : ℕ) (b : Bool) :
    readTicket w Y (order o t,b,v) = gate Y (t,kind o b) (evalWord w Y (order o t) v) :=
  by obtain ⟨i,j,k⟩ := t
     fin_cases o <;> cases b <;>
       simp [readTicket,order,kind,gate,on,active,evalWord,← not_lt,real_inner_comm]

def fetch (l : List Ticket) (p : Part) : Ticket :=
  l.getD p.2 ((0,0,0),false,0)

def assigned (l : List Ticket) (q : Key) (p : Part) : Prop :=
  let z := fetch l p
  z.1 = order p.1 q.1 ∧ kind p.1 z.2.1 = q.2

instance (l : List Ticket) (q : Key) (p : Part) : Decidable (assigned l q p) :=
  by unfold assigned; infer_instance

def moved (l : List Ticket) (p : Part) (n : Fin 35) : ℤ :=
  signed 64 (fetch l p).2.2 (ix p.1 n).val

theorem assigned_value (l : List Ticket) (w : ℕ) (Y : Config) {q : Key} {p : Part}
    (h : assigned l q p) :
    readTicket w Y (fetch l p) = gate Y q (read w Y q.1 (moved l p)) :=
  have h₁ := h.1
  have h₂ := h.2
  calc
    _ = readTicket w Y (order p.1 q.1,(fetch l p).2.1,(fetch l p).2.2) :=
      congrArg (readTicket w Y) (Prod.ext h₁ rfl)
    _ = _ := by rw [ticket_gate,h₂,eval_move]; rfl

end Route
end T22.Moment.MarkCharge
