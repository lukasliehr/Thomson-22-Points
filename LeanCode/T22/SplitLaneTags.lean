import T22.SplitLaneGrid
noncomputable section
open CAP T22.Rank.Labels T22.Split.Layers Finset
namespace T22.Split.Lanes
set_option exponentiation.threshold 5000

open T22.Rank
variable {q : Graph}

def sumV (f : Vertex → ℕ) := Terminal.sumNat (fun i => f (vertex i)) 22
theorem sumV_eq (f : Vertex → ℕ) : sumV f = ∑ i, f i := by
  simp [sumV,Terminal.sumNat_eq,vertex,Nat.mod_eq_of_lt (Fin.isLt _)]

def code (q : Graph) (i j : Vertex) :=
  225 * (edge q i j).toNat + 45 * (degree q i - 4) + 9 * (degree q j - 4) + common q i j

def products (z : ℕ) (k : Vertex) :=
  Nat.mul (Nat.add (col z k) (Nat.mul 9 (ones 220 22)))
    (Nat.add (row z k) (Nat.mul 45 (ones 10 22)))

def grid (z : ℕ) :=
  Nat.sub (Nat.add (Nat.mul 225 z) (sumV (products z))) (Nat.mul 9126 (ones 10 484))

def tag (q : Graph) (k i j : Vertex) :=
  ((edge q i k).toNat + 9) * ((edge q j k).toNat + 45)

theorem outer (a b : Vertex → ℕ) :
    packSum 220 22 (fun i => a (vertex i)) * packSum 10 22 (fun j => b (vertex j)) =
      plane (fun i j => a i * b j) := by
  simp only [plane_eq,packSum,← Fin.sum_univ_eq_sum_range,vertex,Nat.mod_eq_of_lt (Fin.isLt _)]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [show 10*(22*i.val+j.val) = 220*i.val+10*j.val by ring, pow_add]
    ring

theorem outer_eq (h : layout q = true) (k : Vertex) :
    products (bytes (matrix q)) k = plane (tag q k) := by
  rw [products,Nat.mul_eq,Nat.add_eq,Nat.add_eq,col_eq h,row_eq h]
  have a (c w : ℕ) (hw : 0 < w) :
      Nat.mul c (ones w 22) = packSum w 22 (fun _ => c) := by
    rw [Nat.mul_eq,ones_eq _ _ hw,packSum_const w 22 c]
  rw [a _ _ (by decide),a _ _ (by decide),← packSum_add,← packSum_add]
  exact outer (fun i => (edge q i k).toNat+9) (fun j => (edge q j k).toNat+45)

theorem shifted_sum (q : Graph) (i j : Vertex) (hi : 4 ≤ Rank.degree q i)
    (hj : 4 ≤ Rank.degree q j) :
    225 * (edge q i j).toNat + ∑ k, tag q k i j = code q i j + 9126 := by
  have he (u v : Bool) : (u.toNat+9)*(v.toNat+45) =
      (u && v).toNat + 45*u.toNat + 9*v.toNat + 405 := by cases u <;> cases v <;> decide
  simp only [tag,he,sum_add_distrib,←mul_sum,←Rank.degree_eq,←Rank.common_eq,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,code]
  omega

def entry (q : Graph) (i j : Vertex) := (edge q i j).toNat

theorem matrix_eq (h : layout q = true)
    (hd : ∀ i, 4 ≤ Rank.degree q i) : grid (bytes (matrix q)) = plane (code q) :=
  have hz : bytes (matrix q) = plane (entry q) := plane_ext (bytes_lt _) (byte_read h)
  have hr : sumV (products (bytes (matrix q))) = plane (fun i j => ∑ k, tag q k i j) :=
    (sumV_eq _).trans ((sum_congr rfl fun k _ => outer_eq h k).trans (plane_sum _).symm)
  have hu : 9126 * ones 10 484 = plane (fun _ _ => 9126) := by
    rw [plane,ones_eq _ _ (by decide),packSum_const 10 484 9126]
  by
    rw [grid,Nat.sub_eq,Nat.add_eq,Nat.mul_eq,Nat.mul_eq,hr,hu,hz,
      ← plane_mul,←plane_add]
    exact Nat.sub_eq_of_eq_add
      (by rw [←plane_add]; exact congrArg plane (funext fun i => funext fun j => shifted_sum q i j (hd _) (hd _)))

theorem small (hi : ∀ i, degree q i ≤ 8) (i j : Vertex) :
    code q i j < 450 :=
  have a := hi i
  have b := hi j
  have c := common_le q i j
  by unfold code; cases edge q i j <;> simp <;> omega

end T22.Split.Lanes
#print axioms T22.Split.Lanes.matrix_eq
