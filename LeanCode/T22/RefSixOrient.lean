import T22.MomentSixPanels

/-! The four-point certificates contribute 264 oriented triple terms.
The canonical order for their 35 monomials is the one in MomentAdjust. -/
noncomputable section
namespace T22.Moment.QuadCharge.Transfer
open Finset Labelled Labelled.Factory

abbrev Part := Fin 6 × ℕ
abbrev Bucket := Triple × List Part

def order (o : Fin 6) (t : Triple) : Triple :=
  let ⟨i,j,k⟩ := t
  ![(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)] o

def orient (o : Fin 6) (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let ⟨a,b,c⟩ := e
  ![(a,b,c),(b,a,c),(a,c,b),(c,a,b),(b,c,a),(c,b,a)] o

def table : Fin 6 → ℕ := ![0x228607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,
  0x187177db5a179a56281d6543503123cb4d138a1881491c4083040,
  0x2282175e7d969b7145565d84d148e3d028b30d2472041460c1080,
  0x185dc59b7d569e85465d82234c40b3d228e4531852041c90810c0,
  0x1465575a5a079b5e285f71828e2d13cc4d240d107149206043080,
  0x1455959a7576de81871f86228b38c3d13504931051c62090420c0]

def ix (o : Fin 6) (n : Fin 35) : Fin 35 := Fin.ofNat 35 (CAP.slot 6 (table o) n.val)

set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

theorem checked_exp : ∀ o n, exp (ix o n).val = orient o (exp n.val) :=
  by decide +kernel

theorem checked_inj : ∀ o m n, ix o m = ix o n → m = n :=
  by decide +kernel

def perm (o : Fin 6) : Equiv.Perm (Fin 35) :=
  let h : Function.Injective (ix o) := fun i j => checked_inj o i j
  Equiv.ofBijective (ix o) ⟨h,Finite.injective_iff_surjective.mp h⟩

def mon (Y : Config) (t : Triple) (n : ℕ) : ℝ :=
  let ⟨i,j,k⟩ := t
  coord Y i j ^ (exp n).1 * coord Y i k ^ (exp n).2.1 * coord Y j k ^ (exp n).2.2

def ticket (t : Triple) (p : Part) : Ticket := (order p.1 t,p.2)
def moved (p : Part) (n : Fin 35) : ℤ := signed 56 p.2 (ix p.1 n).val

theorem mon_eq (Y : Config) (o : Fin 6) (t : Triple) (n : Fin 35) :
    mon Y (order o t) (ix o n).val = mon Y t n.val :=
  by obtain ⟨i,j,k⟩ := t
     unfold mon
     rw [checked_exp]
     fin_cases o <;> simp [order,orient,coord_swap,mul_assoc,mul_left_comm,mul_comm]

def read (Y : Config) (t : Triple) (f : Fin 35 → ℤ) : ℝ :=
  ∑ n, (f n : ℝ) / 2^42 * mon Y t n.val

theorem read_eq (Y : Config) (t : Triple) (w : ℕ) :
    readTicket Y (t,w) = read Y t (fun n => signed 56 w n.val) :=
  have he := (Fin.sum_univ_eq_sum_range
    (fun n => (signed 56 w n : ℝ)/2^42 * mon Y t n) 35).symm
  by simpa only [readTicket,val3,mon,mul_assoc,read] using! he

theorem read_part (Y : Config) (t : Triple) (p : Part) :
    readTicket Y (ticket t p) = read Y t (moved p) :=
  (read_eq Y (order p.1 t) p.2).trans <|
    ((Equiv.sum_comp (perm p.1) (fun n => (signed 56 p.2 n.val : ℝ) / 2^42 *
      mon Y (order p.1 t) n.val)).symm.trans
      (sum_congr rfl fun n _ => congrArg ((moved p n : ℝ)/2^42 * ·) (mon_eq Y p.1 t n)))

def unpack (b : Bucket) := b.2.map (ticket b.1)
def coeff (p : List Part) (n : Fin 35) := (p.map (fun q => moved q n)).sum

theorem combine (Y : Config) (t : Triple) :
    ∀ p, ((unpack (t,p)).map (readTicket Y)).sum = read Y t (coeff p)
  | [] => by simp [unpack,read,coeff]
  | p::l => by
    have ih := combine Y t l
    simpa only [unpack,List.map_cons,List.sum_cons,read,coeff,Int.cast_add,add_div,add_mul,sum_add_distrib]
      using congrArg₂ (· + ·) (read_part Y t p) ih

end T22.Moment.QuadCharge.Transfer
