import T22.RefMarkedFast

/-! Group accesses to the flattened ticket stream by blocks of 16.
Translate sign-magnitude coefficients into biased natural numbers.
The two bias terms are accounted for before comparing raw sums. -/

noncomputable section
namespace T22.Moment.MarkCharge
namespace Quick
open Route
open QuadCharge.Transfer (table)

def tailAt (l : List Ticket) (i : ℕ) : List Ticket :=
  Nat.rec (motive := fun _ => List Ticket) l (fun _ v => v.drop 16) i

def access (l : List Ticket) (p : Part) : Ticket :=
  (tailAt l (p.2/16)).getD (p.2%16) ((0,0,0),false,0)

abbrev Token := ℕ × ℕ

def payload (l : List Ticket) (p : Part) : Token :=
  (table p.1,(access l p).2.2)

def good (l : List Ticket) (q : Key) (p : Part) : Bool :=
  let z := access l p
  decide (z.1 = QuadCharge.Transfer.order p.1 q.1 ∧ Route.kind p.1 z.2.1 = q.2)

def encoded (z : ℕ) : ℕ :=
  if Nat.blt z 9223372036854775808 then z + 9223372036854775808 else 18446744073709551616 - z

def indexed (p : Token) (n : ℕ) := encoded (CAP.slot 64 p.2 (CAP.slot 6 p.1 n))

def addAt (n : ℕ) : List Token → ℕ
  | [] => 0
  | a::l => indexed a n + addAt n l

def agrees (x : ℕ) (l : List Token) : Bool :=
  (List.range 35).all fun n =>
    encoded (CAP.slot 64 x n) + l.length * 9223372036854775808 ==
      addAt n l + 9223372036854775808

def complete (b : Bank) (tickets : List Ticket) (r : Route.Row) : Bool :=
  r.2.all (good tickets r.1) &&
    agrees (Route.slotWord b r.1) (r.2.map (payload tickets))


open Labelled.Factory

theorem tailAt_eq (l : List Ticket) (i : ℕ) : tailAt l i = l.drop (16*i) := by
  induction i with
  | zero => simp [tailAt]
  | succ i ih =>
    change (tailAt l i).drop 16 = _
    rw [ih,List.drop_drop,Nat.mul_succ]

theorem access_eq (l : List Ticket) (p : Part) : access l p = fetch l p := by
  simp only [access,tailAt_eq,fetch,List.getD_eq_getElem?_getD,List.getElem?_drop,Nat.div_add_mod]

theorem good_iff (l : List Ticket) (q : Key) (p : Part) :
    good l q p = true ↔ Route.assigned l q p := by
  simp only [good,access_eq,decide_eq_true_eq,Route.assigned]

theorem code_eq (x i : ℕ) :
    (encoded (CAP.slot 64 x i) : ℤ) = signed 64 x i + 9223372036854775808 := by
  let z := CAP.slot 64 x i
  have hz : z < 18446744073709551616 := CAP.slot_lt 64 x i
  have e : Nat.land (2^(64-1)-1) z = z % 9223372036854775808 := by
    change (2^(64-1)-1) &&& z = _
    rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod]
  change (encoded z : ℤ) =
    (if z < 9223372036854775808 then (Nat.land (2^(64-1)-1) z : ℤ)
     else -(Nat.land (2^(64-1)-1) z : ℤ)) + 9223372036854775808
  rw [e,encoded]
  by_cases h : z < 9223372036854775808
  · rw [if_pos h,if_pos (Nat.blt_eq.mpr h),Nat.mod_eq_of_lt h]
    omega
  · rw [if_neg h,if_neg (fun e => h (Nat.blt_eq.mp e))]
    rw [Nat.mod_eq_sub_mod (le_of_not_gt h),Nat.mod_eq_of_lt (by omega : z - 9223372036854775808 < 9223372036854775808)]
    omega

theorem table_eq : ∀ o : Fin 6, ∀ n : Fin 35,
    CAP.slot 6 (table o) n.val = (QuadCharge.Transfer.ix o n).val :=
  by decide +kernel

theorem index_eq (l : List Ticket) (p : Part) (n : Fin 35) :
    (indexed (payload l p) n.val : ℤ) = Route.moved l p n + 9223372036854775808 := by
  rw [indexed,code_eq,payload]
  simp only [table_eq,access_eq,Route.moved]

theorem sum_eq (l : List Ticket) (p : List Part) (n : Fin 35) :
    (addAt n.val (p.map (payload l)) : ℤ) =
      Route.coeff l p n + (p.length : ℤ) * 9223372036854775808 := by
  induction p with
  | nil => simp [Route.coeff,addAt]
  | cons a p ih =>
    simp only [List.map_cons,addAt,Nat.cast_add,index_eq,ih,Route.coeff,List.sum_cons,
      List.length_cons,Nat.cast_succ]
    ring

theorem complete_valid (b : Bank) (l : List Ticket) (r : Route.Row)
    (h : complete b l r = true) : valid b l r = true := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact List.all_eq_true.mpr (fun a h => decide_eq_true ((good_iff _ _ _).mp (List.all_eq_true.mp ha a h)))
  · apply decide_eq_true
    intro n
    have e := eq_of_beq (List.all_eq_true.mp hb n.val (List.mem_range.mpr n.isLt))
    have e' := congrArg (fun k : ℕ => (k:ℤ)) e
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,List.length_map,code_eq,sum_eq] at e'
    linarith only [e']

def checked (b : Bank) (tickets : List Ticket) (plan : Plan) : Bool :=
  plan.all (complete b tickets) &&
    Fast.covers tickets.length (plan.flatMap indices) &&
    Fast.certifies b (plan.map Prod.fst)

theorem transfer (b : Bank) (tickets : List Ticket) (w : ℕ) (Y : Config)
    {plan : Plan} (h : checked b tickets plan = true) :
    (∑ i, ∑ j, ∑ k, Q b w Y i j k) = (tickets.map (readTicket w Y)).sum :=
  let ⟨h₀,hk⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hr,hp⟩ := Bool.and_eq_true_iff.mp h₀
  have hc := List.all_eq_true.mpr fun r hr' => complete_valid b tickets r (List.all_eq_true.mp hr r hr')
  Fast.transfer b tickets w Y (plan := plan)
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hc,hp⟩,hk⟩)

end Quick
end T22.Moment.MarkCharge
