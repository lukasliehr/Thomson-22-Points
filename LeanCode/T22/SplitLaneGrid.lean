import T22.SplitLaneWiden
import CAP.Subdivision.BernArray
noncomputable section
set_option exponentiation.threshold 5000
open CAP T22.Rank.Labels T22.Split.Layers Finset
namespace T22.Split.Lanes

def addr (i j : Vertex) := Nat.add (Nat.mul 22 i.val) j.val

theorem decode (i j : Vertex) : vertex (Nat.div (addr i j) 22) = i ∧ vertex (addr i j) = j :=
  (by decide +kernel : ∀ i j : Vertex, vertex (Nat.div (addr i j) 22) = i ∧ vertex (addr i j) = j) i j

theorem fit (i j : Vertex) : addr i j < 484 := by
  change 22*i.val+j.val < 484
  omega

def plane (f : Vertex → Vertex → ℕ) :=
  packSum 10 484 (fun k => f (vertex (Nat.div k 22)) (vertex k))

theorem plane_eq (f : Vertex → Vertex → ℕ) :
    plane f = ∑ i : Vertex, ∑ j : Vertex, f i j * 2^(10*(22*i.val+j.val)) := by
  rw [plane,packSum,show 484 = 22*22 by decide,sum_range_mul' 22]
  simp only [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [add_comm j.val]
    exact congrArg (fun a => a * 2 ^ (10*(22*i.val+j.val)))
      (congrArg₂ f (decode i j).1 (decode i j).2)

theorem plane_add (f g : Vertex → Vertex → ℕ) :
    plane (fun i j => f i j + g i j) = plane f + plane g :=
  packSum_add _ _ _ _

theorem plane_mul (c : ℕ) (f : Vertex → Vertex → ℕ) :
    plane (fun i j => c * f i j) = c * plane f :=
  packSum_mul _ _ _ _

theorem plane_sum (F : Vertex → Vertex → Vertex → ℕ) :
    plane (fun i j => ∑ k, F k i j) = ∑ k, plane (F k) :=
  packSum_sum 10 484 univ (fun k n => F k (vertex (Nat.div n 22)) (vertex n))

theorem plane_slot {f : Vertex → Vertex → ℕ} (h : ∀ i j, f i j < 2^10) (i j : Vertex) :
    slot 10 (plane f) (addr i j) = f i j := by
  rw [plane,slot_packSum _ _ _ (fun _ _ => h _ _) _ (fit i j),
    (decode i j).1,(decode i j).2]

theorem plane_ext {f : Vertex → Vertex → ℕ} {x : ℕ}
    (hs : x < 2^(10*484)) (h : ∀ i j, slot 10 x (addr i j) = f i j) : x = plane f :=
  (packSum_slot 10 484 x hs).symm.trans
    (packSum_congr 10 484 (fun n hn =>
      have eq : addr (vertex (Nat.div n 22)) (vertex n) = n := by
        change 22 * (n / 22 % 22) + n % 22 = n
        rw [Nat.mod_eq_of_lt (by omega : n / 22 < 22),Nat.div_add_mod]
      (congrArg (slot 10 x) eq.symm).trans (h _ _)))

variable {q : Graph}

theorem byte_read (h : layout q = true) (i j : Vertex) :
    slot 10 (bytes (matrix q)) (addr i j) = (edge q i j).toNat :=
  (byte_eq _ (fit i j)).trans (congrArg Bool.toNat (layout_bit h i j))

def col (z : ℕ) (k : Vertex) := Nat.land (Nat.shiftRight z (Nat.mul 10 k.val)) (ones 220 22)
def row (z : ℕ) (k : Vertex) := slot 220 z k.val

theorem row_slot (z : ℕ) (k j : Vertex) :
    slot 10 (row z k) j.val = slot 10 z (addr k j) := by
  change slot 10 ((z >>> (220*k.val)) &&& mask 220) j.val = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  exact (slot_mod 10 (z / 2^(220*k.val)) 22 j.val j.isLt).trans
    (by rw [show 220*k.val = 10*(22*k.val) by ring, slot_div]; rfl)

theorem row_eq (h : layout q = true) (k : Vertex) :
    row (bytes (matrix q)) k = packSum 10 22 (fun j => (edge q (vertex j) k).toNat) :=
  (packSum_slot 10 22 _ (slot_lt 220 (bytes (matrix q)) k.val)).symm.trans
    (packSum_congr _ _ fun j hj => by
      have e := (row_slot (bytes (matrix q)) k ⟨j,hj⟩).trans (byte_read h k ⟨j,hj⟩)
      simpa only [row,vertex,Nat.mod_eq_of_lt hj,Rank.edge_swap q k] using! e)

theorem col_eq (h : layout q = true) (k : Vertex) :
    col (bytes (matrix q)) k = packSum 220 22 (fun i => (edge q (vertex i) k).toNat) := by
  let w := bytes (matrix q) >>> (10*k.val)
  have hw : w < 2^(220*22) :=
    Nat.shiftRight_le _ _ |>.trans_lt (bytes_lt (matrix q))
  change (w &&& ones 220 22) = _
  rw [ones_eq _ _ (by decide),← packSum_slot 220 22 w hw,
    packSum_and _ _ _ _ (fun j _ => slot_lt 220 w j) (fun _ _ => by decide)]
  refine packSum_congr _ _ fun i hi => ?_
  have hb := byte_read h ⟨i,hi⟩ k
  have hu : slot 220 w i &&& 1 = slot 10 (bytes (matrix q)) (addr ⟨i,hi⟩ k) % 2 := by
    rw [Nat.and_one_is_mod,slot_eq,slot_eq,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^220),
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^10)]
    simp only [w,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add]
    rw [show 10*k.val + 220*i = 10 * (addr ⟨i,hi⟩ k) by change _ = 10 * (22*i+k.val); ring]
  have small : (edge q ⟨i,hi⟩ k).toNat < 2 := by cases edge q ⟨i,hi⟩ k <;> decide
  rw [hu,hb,Nat.mod_eq_of_lt small]
  simp only [vertex,Nat.mod_eq_of_lt hi]

end T22.Split.Lanes
#print axioms T22.Split.Lanes.col_eq
