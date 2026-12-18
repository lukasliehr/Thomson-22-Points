import T22.LocalSevenLift

/-! The signed arithmetic used to price every tensor entry is linear
under the common packing, even when a coefficient is negative. -/
noncomputable section
namespace T22.Seven
open CAP Finset Price.Chart.Fit
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 16000

def encode (f : Tape ℤ) : ℤ :=
  ∑ a, ∑ b, ∑ c, f a b c * (2:ℤ)^(256*Side.addr a b c)

theorem enc_nat (g : ℕ → ℕ) :
    (packSum 256 216 g:ℤ) =
      encode (fun a b c => (g (Side.addr a b c):ℤ)) := by
  simp only [packSum,Side.cube,encode,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem enc_const (k : ℕ) :
    (k*full:ℕ) = encode (fun _ _ _ => (k:ℤ)) := by
  rw [full,ones_eq _ _ (by decide),← packSum_const,enc_nat]

theorem enc_add (f g : Tape ℤ) :
    encode (fun a b c => f a b c + g a b c) = encode f + encode g := by
  simp only [encode,add_mul,sum_add_distrib]

theorem enc_sub (f g : Tape ℤ) :
    encode (fun a b c => f a b c - g a b c) = encode f - encode g := by
  simp only [encode,sub_mul,sum_sub_distrib]

theorem enc_mul (k : ℤ) (f : Tape ℤ) :
    encode (fun a b c => k*f a b c) = k*encode f := by
  simp only [encode,mul_sum,mul_assoc]

theorem product (f g h : Side.Vect) :
    ((Side.gather 9216 f * Side.gather 1536 g * Side.gather 256 h:ℕ):ℤ) =
      encode (fun a b c => ((f a*g b*h c:ℕ):ℤ)) := by
  simp only [encode,Side.gather_eq,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum _ _ ((f a:ℤ) * 2^(9216*a.val)),sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [show 256*Side.addr a b c = 9216*a.val + 1536*b.val + 256*c.val by unfold Side.addr; omega,
      pow_add,pow_add]
  ring

theorem packed_eq (x y z : Ray) (l : List Term) :
    packed x y z l = encode (predicted x y z l) := by
  induction l with
  | nil => simp only [packed,encode,predicted,List.map_nil,List.sum_nil,zero_mul,sum_const_zero]
  | cons q l ih =>
    have h : predicted x y z (q::l) =
        (fun a b c => mon x y z q a b c + predicted x y z l a b c) :=
      by funext a b c; simp only [predicted,List.map_cons,List.sum_cons]
    rw [h,enc_add,← ih]
    have hm : encode (mon x y z q) =
        mult q * ((spread 9216 x q.i * spread 1536 y q.j * spread 256 z q.k:ℕ):ℤ) := by
      unfold mon spread
      rw [enc_mul,product]
    rw [hm]
    simp only [packed,List.map_cons,List.sum_cons,Nat.mul_eq]

theorem raw_eq (w : Bool) (i j k : ℕ) (r : Fin 12) :
    raw w i j k r = encode (fun a b c => tensor w i j k a b c r) := by
  let V := column w i j k r
  have he : packSum 64 216 (slot 64 V) = V :=
    packSum_slot _ _ _ (CAP.slot_lt 13824 _ _)
  have ht := T22.RankBern.repack_spec 64 256 8 216 (slot 64 V)
    (by decide) (fun j _ => slot_lt _ _ j)
  rw [he] at ht
  have e : ((2^28:ℕ):ℤ) = 2^28 := by norm_num
  change (T22.RankBern.repack 64 256 8 216 V:ℤ) - ((Nat.mul (2^28) full:ℕ):ℤ) = _
  rw [ht,enc_nat,Nat.mul_eq,enc_const,←enc_sub]
  simp only [e,tensor,V,Side.addr]

theorem target_eq (d w : Bool) (i j k : ℕ) :
    target d w i j k = encode (amount d w i j k) := by
  unfold amount target
  cases d <;> simp only [Bool.false_eq_true,if_true,if_false,raw_eq,Nat.mul_eq,enc_const,
    enc_sub,enc_add,enc_mul,Nat.cast_ofNat]

def signal (d w : Bool) (l : List Term) (i j k : ℕ) (a b c : Fin 6) :=
  (bias:ℤ) + (D:ℤ)*amount d w i j k a b c -
    ((weight d:ℤ)*U)*predicted (ray w false i) (ray false w j) (ray false w k) l a b c

theorem code_eq (d w : Bool) (l : List Term) (i j k : ℕ) :
    code d w l i j k = encode (signal d w l i j k) := by
  unfold signal code ceilingBits
  rw [Nat.mul_eq,enc_const,target_eq,packed_eq,enc_sub,enc_add,enc_mul,enc_mul]

end T22.Seven
