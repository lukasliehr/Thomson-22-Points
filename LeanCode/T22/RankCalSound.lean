import T22.RankCalNonneg

/-! Recover each signed homogeneous ratio test from the fast comparisons. -/
noncomputable section
namespace T22.Price.Cal.Coeff
open T22.Price.Cal.Core 
open T22.Price.Lanes (Box left right cut lo hi every idx Order)
open CAP.Enum CAP
set_option maxHeartbeats 3000000

private theorem aux0 {s : ℕ} {g : ℤ} {z0 : ℕ} {m0 : ℤ}
    (hg : (s:ℤ) = g) (h0 : (z0:ℤ) = m0) :
    (((1024 * s^19) * z0:ℕ):ℤ) = (· * ·) (1024 * g^19) m0 := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hg, h0]

private theorem aux1 {s : ℕ} {g : ℤ} {z1 : ℕ} {m1 : ℤ} {z3 : ℕ} {m3 : ℤ}
    (hg : (s:ℤ) = g) (h1 : (z1:ℤ) = m1) (h3 : (z3:ℤ) = m3) :
    (((1024 * s^16) * z3:ℕ):ℤ) - ((2048 * s^18) * z1:ℕ) = ((· + ·) ((· * ·) (-2048*g^18) m1) ((· * ·) (1024*g^16) m3)) := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hg, h1, h3]
  ring

private theorem aux2 {s : ℕ} {g : ℤ} {z1 : ℕ} {m1 : ℤ} {z3 : ℕ} {m3 : ℤ} {z5 : ℕ} {m5 : ℤ}
    (hg : (s:ℤ) = g) (h1 : (z1:ℤ) = m1) (h3 : (z3:ℤ) = m3) (h5 : (z5:ℤ) = m5) :
    (((3072 * s^16) * z3:ℕ):ℤ) - ((2048 * s^18) * z1 + (768 * s^14) * z5:ℕ) = ((· + ·) ((· * ·) (-2048*g^18) m1) ((· + ·) ((· * ·) (3072*g^16) m3) ((· * ·) (-768*g^14) m5))) := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hg, h1, h3, h5, Nat.cast_add]
  ring

private theorem aux3 {s : ℕ} {g : ℤ} {z1 : ℕ} {m1 : ℤ} {z3 : ℕ} {m3 : ℤ} {z5 : ℕ} {m5 : ℤ} {z7 : ℕ} {m7 : ℤ}
    (hg : (s:ℤ) = g) (h1 : (z1:ℤ) = m1) (h3 : (z3:ℤ) = m3) (h5 : (z5:ℤ) = m5) (h7 : (z7:ℤ) = m7) :
    (((6144 * s^16) * z3 + (640 * s^12) * z7:ℕ):ℤ) - ((2048 * s^18) * z1 + (3840 * s^14) * z5:ℕ) = ((· + ·) ((· * ·) (-2048*g^18) m1) ((· + ·) ((· * ·) (6144*g^16) m3) ((· + ·) ((· * ·) (-3840*g^14) m5) ((· * ·) (640*g^12) m7)))) := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hg, h1, h3, h5, h7, Nat.cast_add]
  ring

private theorem aux4 {s : ℕ} {g : ℤ} {z1 : ℕ} {m1 : ℤ} {z3 : ℕ} {m3 : ℤ} {z5 : ℕ} {m5 : ℤ} {z7 : ℕ} {m7 : ℤ} {z9 : ℕ} {m9 : ℤ}
    (hg : (s:ℤ) = g) (h1 : (z1:ℤ) = m1) (h3 : (z3:ℤ) = m3) (h5 : (z5:ℤ) = m5) (h7 : (z7:ℤ) = m7) (h9 : (z9:ℤ) = m9) :
    (((10240 * s^16) * z3 + (4480 * s^12) * z7:ℕ):ℤ) - ((2048 * s^18) * z1 + (11520 * s^14) * z5 + (560 * s^10) * z9:ℕ) = ((· + ·) ((· * ·) (-2048*g^18) m1) ((· + ·) ((· * ·) (10240*g^16) m3) ((· + ·) ((· * ·) (-11520*g^14) m5) ((· + ·) ((· * ·) (4480*g^12) m7) ((· * ·) (-560*g^10) m9))))) := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hg, h1, h3, h5, h7, h9, Nat.cast_add]
  ring

private theorem aux5 {s : ℕ} {g : ℤ} {z1 : ℕ} {m1 : ℤ} {z3 : ℕ} {m3 : ℤ} {z5 : ℕ} {m5 : ℤ} {z7 : ℕ} {m7 : ℤ} {z9 : ℕ} {m9 : ℤ} {z11 : ℕ} {m11 : ℤ}
    (hg : (s:ℤ) = g) (h1 : (z1:ℤ) = m1) (h3 : (z3:ℤ) = m3) (h5 : (z5:ℤ) = m5) (h7 : (z7:ℤ) = m7) (h9 : (z9:ℤ) = m9) (h11 : (z11:ℤ) = m11) :
    (((15360 * s^16) * z3 + (17920 * s^12) * z7 + (504 * s^8) * z11:ℕ):ℤ) - ((2048 * s^18) * z1 + (26880 * s^14) * z5 + (5040 * s^10) * z9:ℕ) = ((· + ·) ((· * ·) (-2048*g^18) m1) ((· + ·) ((· * ·) (15360*g^16) m3) ((· + ·) ((· * ·) (-26880*g^14) m5) ((· + ·) ((· * ·) (17920*g^12) m7) ((· + ·) ((· * ·) (-5040*g^10) m9) ((· * ·) (504*g^8) m11)))))) := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hg, h1, h3, h5, h7, h9, h11, Nat.cast_add]
  ring

private theorem aux6 {s : ℕ} {g : ℤ} {z1 : ℕ} {m1 : ℤ} {z3 : ℕ} {m3 : ℤ} {z5 : ℕ} {m5 : ℤ} {z7 : ℕ} {m7 : ℤ} {z9 : ℕ} {m9 : ℤ} {z11 : ℕ} {m11 : ℤ} {z13 : ℕ} {m13 : ℤ}
    (hg : (s:ℤ) = g) (h1 : (z1:ℤ) = m1) (h3 : (z3:ℤ) = m3) (h5 : (z5:ℤ) = m5) (h7 : (z7:ℤ) = m7) (h9 : (z9:ℤ) = m9) (h11 : (z11:ℤ) = m11) (h13 : (z13:ℤ) = m13) :
    (((21504 * s^16) * z3 + (53760 * s^12) * z7 + (5544 * s^8) * z11:ℕ):ℤ) - ((2048 * s^18) * z1 + (53760 * s^14) * z5 + (25200 * s^10) * z9 + (462 * s^6) * z13:ℕ) = ((· + ·) ((· * ·) (-2048*g^18) m1) ((· + ·) ((· * ·) (21504*g^16) m3) ((· + ·) ((· * ·) (-53760*g^14) m5) ((· + ·) ((· * ·) (53760*g^12) m7) ((· + ·) ((· * ·) (-25200*g^10) m9) ((· + ·) ((· * ·) (5544*g^8) m11) ((· * ·) (-462*g^6) m13))))))) := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hg, h1, h3, h5, h7, h9, h11, h13, Nat.cast_add]
  ring

private theorem aux7 {s : ℕ} {g : ℤ} {z1 : ℕ} {m1 : ℤ} {z3 : ℕ} {m3 : ℤ} {z5 : ℕ} {m5 : ℤ} {z7 : ℕ} {m7 : ℤ} {z9 : ℕ} {m9 : ℤ} {z11 : ℕ} {m11 : ℤ} {z13 : ℕ} {m13 : ℤ} {z15 : ℕ} {m15 : ℤ}
    (hg : (s:ℤ) = g) (h1 : (z1:ℤ) = m1) (h3 : (z3:ℤ) = m3) (h5 : (z5:ℤ) = m5) (h7 : (z7:ℤ) = m7) (h9 : (z9:ℤ) = m9) (h11 : (z11:ℤ) = m11) (h13 : (z13:ℤ) = m13) (h15 : (z15:ℤ) = m15) :
    (((28672 * s^16) * z3 + (134400 * s^12) * z7 + (33264 * s^8) * z11 + (429 * s^4) * z15:ℕ):ℤ) - ((2048 * s^18) * z1 + (96768 * s^14) * z5 + (92400 * s^10) * z9 + (6006 * s^6) * z13:ℕ) = ((· + ·) ((· * ·) (-2048*g^18) m1) ((· + ·) ((· * ·) (28672*g^16) m3) ((· + ·) ((· * ·) (-96768*g^14) m5) ((· + ·) ((· * ·) (134400*g^12) m7) ((· + ·) ((· * ·) (-92400*g^10) m9) ((· + ·) ((· * ·) (33264*g^8) m11) ((· + ·) ((· * ·) (-6006*g^6) m13) ((· * ·) (429*g^4) m15)))))))) := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hg, h1, h3, h5, h7, h9, h11, h13, h15, Nat.cast_add]
  ring

theorem grid_eq : (gridN:ℤ) = grid := rfl

variable {a b : ℕ} (ha : a ≤ 2^36) (hb : b ≤ 2^36)
include ha hb

theorem dn_eq (j : J) : (dn a b j : ℤ) = den a b j := by
  simp only [dn,den,mix,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,grid_eq,d1 ha hb]

omit ha hb
section
variable (j : J) (f : ℕ → ℕ)
variable (h0 : (f 0 : ℤ) = mon0 a b j)
variable (h1 : (f 1 : ℤ) = mon1 a b j)
variable (h3 : (f 3 : ℤ) = mon3 a b j)
variable (h5 : (f 5 : ℤ) = mon5 a b j)
variable (h7 : (f 7 : ℤ) = mon7 a b j)
variable (h9 : (f 9 : ℤ) = mon9 a b j)
variable (h11 : (f 11 : ℤ) = mon11 a b j)
variable (h13 : (f 13 : ℤ) = mon13 a b j)
variable (h15 : (f 15 : ℤ) = mon15 a b j)
include h0 in
theorem baseF : (posF f 0 : ℤ) = num a b 0 j :=
  aux0 grid_eq h0

include h1 h3 in
theorem numF1 : (posF f 1 : ℤ) - negF f 1 = num a b 1 j :=
  aux1 grid_eq h1 h3

include h1 h3 h5 in
theorem numF2 : (posF f 2 : ℤ) - negF f 2 = num a b 2 j :=
  aux2 grid_eq h1 h3 h5

include h1 h3 h5 h7 in
theorem numF3 : (posF f 3 : ℤ) - negF f 3 = num a b 3 j :=
  aux3 grid_eq h1 h3 h5 h7

include h1 h3 h5 h7 h9 in
theorem numF4 : (posF f 4 : ℤ) - negF f 4 = num a b 4 j :=
  aux4 grid_eq h1 h3 h5 h7 h9

include h1 h3 h5 h7 h9 h11 in
theorem numF5 : (posF f 5 : ℤ) - negF f 5 = num a b 5 j :=
  aux5 grid_eq h1 h3 h5 h7 h9 h11

include h1 h3 h5 h7 h9 h11 h13 in
theorem numF6 : (posF f 6 : ℤ) - negF f 6 = num a b 6 j :=
  aux6 grid_eq h1 h3 h5 h7 h9 h11 h13

include h1 h3 h5 h7 h9 h11 h13 h15 in
theorem numF7 : (posF f 7 : ℤ) - negF f 7 = num a b 7 j :=
  aux7 grid_eq h1 h3 h5 h7 h9 h11 h13 h15


include h1 h3 h5 h7 h9 h11 h13 h15 in
theorem numF (k : Order) : (posF f (k.val+1) : ℤ) - negF f (k.val+1) = num a b (k.val+1) j := by
  fin_cases k
  · exact numF1 j f h1 h3
  · exact numF2 j f h1 h3 h5
  · exact numF3 j f h1 h3 h5 h7
  · exact numF4 j f h1 h3 h5 h7 h9
  · exact numF5 j f h1 h3 h5 h7 h9 h11
  · exact numF6 j f h1 h3 h5 h7 h9 h11 h13
  · exact numF7 j f h1 h3 h5 h7 h9 h11 h13 h15

end
include ha hb
theorem base_eq (j : J) : (pos a b j 0 : ℤ) = num a b 0 j :=
  baseF j (digits a b j) (d0 ha hb j)

theorem num_eq (j : J) (k : Order) :
    (pos a b j (k.val+1) : ℤ) - neg a b j (k.val+1) = num a b (k.val+1) j :=
  numF j (digits a b j) (d1 ha hb j) (d3 ha hb j) (d5 ha hb j) (d7 ha hb j) (d9 ha hb j) (d11 ha hb j) (d13 ha hb j) (d15 ha hb j) k

omit ha hb in
theorem scaled {x y v d : ℕ}
    (h : (y <<< 26) + v*d ≤ (x <<< 26) + (d <<< 28)) :
    ((v:ℤ) - 2^28) * d ≤ 2^26*((x:ℤ)-y) :=
  have he : y * (2:ℤ)^26 + v*(d:ℤ) ≤ x*2^26 + d*2^28 := by
    simp only [Nat.shiftLeft_eq] at h
    exact_mod_cast h
  by linarith only [he]

end T22.Price.Cal.Coeff
