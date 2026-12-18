import T22.ForceOrders

/-! Clear the square roots separately for each harmonic order. -/

open scoped RealInnerProductSpace
noncomputable section
namespace T22.Force

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


def axisA (r s : ℝ) := 2*(r+s)
def axisB (r s : ℝ) := 2*(r-s)
def azX (b p : ℝ) := p*b^2
def azW (a p q : ℝ) := q*(8*p-a^2)

theorem sqrt_coord {t : ℝ} (h : 0 < t) (r : ℝ) :
    (r / Real.sqrt (2*t)) = (2*r) / (4*Real.sqrt (t/2)) := by
  rw [show (2:ℝ)*t = 2^2*(t/2) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  field_simp; ring

def wave0 (_X _W : ℝ) := 1

theorem wave0_eq (A B p q : ℝ) (_hp : 0 < p) (_hq : 0 < q) :
    (p*q)^0 * radial (A/(4*p)) (B/(4*q)) 0 =
      wave0 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 1 := by
  norm_num [wave0, radial]

def wave2 (X W : ℝ) := (2*X + (-1)*W)

theorem wave2_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^2 * radial (A/(4*p)) (B/(4*q)) 2 =
      wave2 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 32 := by
  simp only [wave2, radial, azX, azW]
  field_simp; ring

def wave4 (X W : ℝ) := (8*X^2 + ((-8)*X*W + 1*W^2))

theorem wave4_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^4 * radial (A/(4*p)) (B/(4*q)) 4 =
      wave4 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 1024 := by
  simp only [wave4, radial, azX, azW]
  field_simp; ring

def wave6 (X W : ℝ) := ((32*X^3 + (-48)*X^2*W) + (18*X*W^2 + (-1)*W^3))

theorem wave6_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^6 * radial (A/(4*p)) (B/(4*q)) 6 =
      wave6 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 32768 := by
  simp only [wave6, radial, azX, azW]
  field_simp; ring

def wave8 (X W : ℝ) := ((128*X^4 + (-256)*X^3*W) + (160*X^2*W^2 + ((-32)*X*W^3 + 1*W^4)))

theorem wave8_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^8 * radial (A/(4*p)) (B/(4*q)) 8 =
      wave8 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 1048576 := by
  simp only [wave8, radial, azX, azW]
  field_simp; ring

def wave10 (X W : ℝ) := ((512*X^5 + ((-1280)*X^4*W + 1120*X^3*W^2)) + ((-400)*X^2*W^3 + (50*X*W^4 + (-1)*W^5)))

theorem wave10_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^10 * radial (A/(4*p)) (B/(4*q)) 10 =
      wave10 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 33554432 := by
  simp only [wave10, radial, azX, azW]
  field_simp; ring

def wave12 (X W : ℝ) := ((2048*X^6 + ((-6144)*X^5*W + 6912*X^4*W^2)) + (((-3584)*X^3*W^3 + 840*X^2*W^4) + ((-72)*X*W^5 + 1*W^6)))

theorem wave12_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^12 * radial (A/(4*p)) (B/(4*q)) 12 =
      wave12 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 1073741824 := by
  simp only [wave12, radial, azX, azW]
  field_simp; ring

def wave14 (X W : ℝ) := (((8192*X^7 + (-28672)*X^6*W) + (39424*X^5*W^2 + (-26880)*X^4*W^3)) + ((9408*X^3*W^4 + (-1568)*X^2*W^5) + (98*X*W^6 + (-1)*W^7)))

theorem wave14_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^14 * radial (A/(4*p)) (B/(4*q)) 14 =
      wave14 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 34359738368 := by
  simp only [wave14, radial, azX, azW]
  field_simp; ring

def radial1m0 (A P : ℝ) := 1*A

theorem radial1m0_eq (A p : ℝ) (hp : 0 < p) :
    p^1 * amp1m0 (A/(4*p)) =
      radial1m0 A (2*p^2) / 4 := by
  simp only [radial1m0, amp1m0]
  field_simp <;> ring

def radial2m0 (A P : ℝ) := ((-8)*P + 3*A^2)

theorem radial2m0_eq (A p : ℝ) (hp : 0 < p) :
    p^2 * amp2m0 (A/(4*p)) =
      radial2m0 A (2*p^2) / 32 := by
  simp only [radial2m0, amp2m0]
  field_simp; ring

def radial2m2 (A P : ℝ) := 3

theorem radial2m2_eq (A p : ℝ) (_hp : 0 < p) :
    p^0 * amp2m2 (A/(4*p)) =
      radial2m2 A (2*p^2) / 1 := by
  simp only [radial2m2, amp2m2]
  field_simp; ring

def radial3m0 (A P : ℝ) := ((-24)*A*P + 5*A^3)

theorem radial3m0_eq (A p : ℝ) (hp : 0 < p) :
    p^3 * amp3m0 (A/(4*p)) =
      radial3m0 A (2*p^2) / 128 := by
  simp only [radial3m0, amp3m0]
  field_simp; ring

def radial3m2 (A P : ℝ) := 15*A

theorem radial3m2_eq (A p : ℝ) (hp : 0 < p) :
    p^1 * amp3m2 (A/(4*p)) =
      radial3m2 A (2*p^2) / 4 := by
  simp only [radial3m2, amp3m2]
  field_simp <;> ring

def radial4m0 (A P : ℝ) := (192*P^2 + ((-240)*A^2*P + 35*A^4))

theorem radial4m0_eq (A p : ℝ) (hp : 0 < p) :
    p^4 * amp4m0 (A/(4*p)) =
      radial4m0 A (2*p^2) / 2048 := by
  simp only [radial4m0, amp4m0]
  field_simp; ring

def radial4m2 (A P : ℝ) := ((-120)*P + 105*A^2)

theorem radial4m2_eq (A p : ℝ) (hp : 0 < p) :
    p^2 * amp4m2 (A/(4*p)) =
      radial4m2 A (2*p^2) / 32 := by
  simp only [radial4m2, amp4m2]
  field_simp; ring

def radial4m4 (A P : ℝ) := 105

theorem radial4m4_eq (A p : ℝ) (_hp : 0 < p) :
    p^0 * amp4m4 (A/(4*p)) =
      radial4m4 A (2*p^2) / 1 := by
  simp only [radial4m4, amp4m4]
  field_simp; ring

def radial5m0 (A P : ℝ) := (960*A*P^2 + ((-560)*A^3*P + 63*A^5))

theorem radial5m0_eq (A p : ℝ) (hp : 0 < p) :
    p^5 * amp5m0 (A/(4*p)) =
      radial5m0 A (2*p^2) / 8192 := by
  simp only [radial5m0, amp5m0]
  field_simp; ring

def radial5m2 (A P : ℝ) := ((-840)*A*P + 315*A^3)

theorem radial5m2_eq (A p : ℝ) (hp : 0 < p) :
    p^3 * amp5m2 (A/(4*p)) =
      radial5m2 A (2*p^2) / 128 := by
  simp only [radial5m2, amp5m2]
  field_simp; ring

def radial5m4 (A P : ℝ) := 945*A

theorem radial5m4_eq (A p : ℝ) (hp : 0 < p) :
    p^1 * amp5m4 (A/(4*p)) =
      radial5m4 A (2*p^2) / 4 := by
  simp only [radial5m4, amp5m4]
  field_simp <;> ring

def radial6m0 (A P : ℝ) := (((-2560)*P^3 + 6720*A^2*P^2) + ((-2520)*A^4*P + 231*A^6))

theorem radial6m0_eq (A p : ℝ) (hp : 0 < p) :
    p^6 * amp6m0 (A/(4*p)) =
      radial6m0 A (2*p^2) / 65536 := by
  simp only [radial6m0, amp6m0]
  field_simp; ring

def radial6m2 (A P : ℝ) := (6720*P^2 + ((-15120)*A^2*P + 3465*A^4))

theorem radial6m2_eq (A p : ℝ) (hp : 0 < p) :
    p^4 * amp6m2 (A/(4*p)) =
      radial6m2 A (2*p^2) / 2048 := by
  simp only [radial6m2, amp6m2]
  field_simp; ring

def radial6m4 (A P : ℝ) := ((-7560)*P + 10395*A^2)

theorem radial6m4_eq (A p : ℝ) (hp : 0 < p) :
    p^2 * amp6m4 (A/(4*p)) =
      radial6m4 A (2*p^2) / 32 := by
  simp only [radial6m4, amp6m4]
  field_simp; ring

def radial6m6 (A P : ℝ) := 10395

theorem radial6m6_eq (A p : ℝ) (_hp : 0 < p) :
    p^0 * amp6m6 (A/(4*p)) =
      radial6m6 A (2*p^2) / 1 := by
  simp only [radial6m6, amp6m6]
  field_simp; ring

def radial7m0 (A P : ℝ) := (((-17920)*A*P^3 + 20160*A^3*P^2) + ((-5544)*A^5*P + 429*A^7))

theorem radial7m0_eq (A p : ℝ) (hp : 0 < p) :
    p^7 * amp7m0 (A/(4*p)) =
      radial7m0 A (2*p^2) / 262144 := by
  simp only [radial7m0, amp7m0]
  field_simp; ring

def radial7m2 (A P : ℝ) := (60480*A*P^2 + ((-55440)*A^3*P + 9009*A^5))

theorem radial7m2_eq (A p : ℝ) (hp : 0 < p) :
    p^5 * amp7m2 (A/(4*p)) =
      radial7m2 A (2*p^2) / 8192 := by
  simp only [radial7m2, amp7m2]
  field_simp; ring

def radial7m4 (A P : ℝ) := ((-83160)*A*P + 45045*A^3)

theorem radial7m4_eq (A p : ℝ) (hp : 0 < p) :
    p^3 * amp7m4 (A/(4*p)) =
      radial7m4 A (2*p^2) / 128 := by
  simp only [radial7m4, amp7m4]
  field_simp; ring

def radial7m6 (A P : ℝ) := 135135*A

theorem radial7m6_eq (A p : ℝ) (hp : 0 < p) :
    p^1 * amp7m6 (A/(4*p)) =
      radial7m6 A (2*p^2) / 4 := by
  simp only [radial7m6, amp7m6]
  field_simp <;> ring

def radial8m0 (A P : ℝ) := ((143360*P^4 + (-645120)*A^2*P^3) + (443520*A^4*P^2 + ((-96096)*A^6*P + 6435*A^8)))

theorem radial8m0_eq (A p : ℝ) (hp : 0 < p) :
    p^8 * amp8m0 (A/(4*p)) =
      radial8m0 A (2*p^2) / 8388608 := by
  simp only [radial8m0, amp8m0]
  field_simp; ring

def radial8m2 (A P : ℝ) := (((-161280)*P^3 + 665280*A^2*P^2) + ((-360360)*A^4*P + 45045*A^6))

theorem radial8m2_eq (A p : ℝ) (hp : 0 < p) :
    p^6 * amp8m2 (A/(4*p)) =
      radial8m2 A (2*p^2) / 65536 := by
  simp only [radial8m2, amp8m2]
  field_simp; ring

def radial8m4 (A P : ℝ) := (665280*P^2 + ((-2162160)*A^2*P + 675675*A^4))

theorem radial8m4_eq (A p : ℝ) (hp : 0 < p) :
    p^4 * amp8m4 (A/(4*p)) =
      radial8m4 A (2*p^2) / 2048 := by
  simp only [radial8m4, amp8m4]
  field_simp; ring

def radial8m6 (A P : ℝ) := ((-1081080)*P + 2027025*A^2)

theorem radial8m6_eq (A p : ℝ) (hp : 0 < p) :
    p^2 * amp8m6 (A/(4*p)) =
      radial8m6 A (2*p^2) / 32 := by
  simp only [radial8m6, amp8m6]
  field_simp; ring

def radial8m8 (A P : ℝ) := 2027025

theorem radial8m8_eq (A p : ℝ) (_hp : 0 < p) :
    p^0 * amp8m8 (A/(4*p)) =
      radial8m8 A (2*p^2) / 1 := by
  simp only [radial8m8, amp8m8]
  field_simp; ring

def radial10m0 (A P : ℝ) := (((-2064384)*P^5 + (14192640*A^2*P^4 + (-15375360)*A^4*P^3)) + (5765760*A^6*P^2 + ((-875160)*A^8*P + 46189*A^10)))

theorem radial10m0_eq (A p : ℝ) (hp : 0 < p) :
    p^10 * amp10m0 (A/(4*p)) =
      radial10m0 A (2*p^2) / 268435456 := by
  simp only [radial10m0, amp10m0]
  field_simp; ring

def radial10m2 (A P : ℝ) := ((14192640*P^4 + (-92252160)*A^2*P^3) + (86486400*A^4*P^2 + ((-24504480)*A^6*P + 2078505*A^8)))

theorem radial10m2_eq (A p : ℝ) (hp : 0 < p) :
    p^8 * amp10m2 (A/(4*p)) =
      radial10m2 A (2*p^2) / 8388608 := by
  simp only [radial10m2, amp10m2]
  field_simp; ring

def radial10m4 (A P : ℝ) := (((-23063040)*P^3 + 129729600*A^2*P^2) + ((-91891800)*A^4*P + 14549535*A^6))

theorem radial10m4_eq (A p : ℝ) (hp : 0 < p) :
    p^6 * amp10m4 (A/(4*p)) =
      radial10m4 A (2*p^2) / 65536 := by
  simp only [radial10m4, amp10m4]
  field_simp; ring

def radial10m6 (A P : ℝ) := (129729600*P^2 + ((-551350800)*A^2*P + 218243025*A^4))

theorem radial10m6_eq (A p : ℝ) (hp : 0 < p) :
    p^4 * amp10m6 (A/(4*p)) =
      radial10m6 A (2*p^2) / 2048 := by
  simp only [radial10m6, amp10m6]
  field_simp; ring

def radial10m8 (A P : ℝ) := ((-275675400)*P + 654729075*A^2)

theorem radial10m8_eq (A p : ℝ) (hp : 0 < p) :
    p^2 * amp10m8 (A/(4*p)) =
      radial10m8 A (2*p^2) / 32 := by
  simp only [radial10m8, amp10m8]
  field_simp; ring

def radial10m10 (A P : ℝ) := 654729075

theorem radial10m10_eq (A p : ℝ) (_hp : 0 < p) :
    p^0 * amp10m10 (A/(4*p)) =
      radial10m10 A (2*p^2) / 1 := by
  simp only [radial10m10, amp10m10]
  field_simp; ring

def radial11m0 (A P : ℝ) := (((-22708224)*A*P^5 + (61501440*A^3*P^4 + (-46126080)*A^5*P^3)) + (14002560*A^7*P^2 + ((-1847560)*A^9*P + 88179*A^11)))

theorem radial11m0_eq (A p : ℝ) (hp : 0 < p) :
    p^11 * amp11m0 (A/(4*p)) =
      radial11m0 A (2*p^2) / 1073741824 := by
  simp only [radial11m0, amp11m0]
  field_simp; ring

def radial11m2 (A P : ℝ) := ((184504320*A*P^4 + (-461260800)*A^3*P^3) + (294053760*A^5*P^2 + ((-66512160)*A^7*P + 4849845*A^9)))

theorem radial11m2_eq (A p : ℝ) (hp : 0 < p) :
    p^9 * amp11m2 (A/(4*p)) =
      radial11m2 A (2*p^2) / 33554432 := by
  simp only [radial11m2, amp11m2]
  field_simp; ring

def radial11m4 (A P : ℝ) := (((-345945600)*A*P^3 + 735134400*A^3*P^2) + ((-349188840)*A^5*P + 43648605*A^7))

theorem radial11m4_eq (A p : ℝ) (hp : 0 < p) :
    p^7 * amp11m4 (A/(4*p)) =
      radial11m4 A (2*p^2) / 262144 := by
  simp only [radial11m4, amp11m4]
  field_simp; ring

def radial11m6 (A P : ℝ) := (2205403200*A*P^2 + ((-3491888400)*A^3*P + 916620705*A^5))

theorem radial11m6_eq (A p : ℝ) (hp : 0 < p) :
    p^5 * amp11m6 (A/(4*p)) =
      radial11m6 A (2*p^2) / 8192 := by
  simp only [radial11m6, amp11m6]
  field_simp; ring

def radial11m8 (A P : ℝ) := ((-5237832600)*A*P + 4583103525*A^3)

theorem radial11m8_eq (A p : ℝ) (hp : 0 < p) :
    p^3 * amp11m8 (A/(4*p)) =
      radial11m8 A (2*p^2) / 128 := by
  simp only [radial11m8, amp11m8]
  field_simp; ring

def radial11m10 (A P : ℝ) := 13749310575*A

theorem radial11m10_eq (A p : ℝ) (hp : 0 < p) :
    p^1 * amp11m10 (A/(4*p)) =
      radial11m10 A (2*p^2) / 4 := by
  simp only [radial11m10, amp11m10]
  field_simp <;> ring

def radial12m0 (A P : ℝ) := ((60555264*P^6 + ((-590413824)*A^2*P^5 + 922521600*A^4*P^4)) + (((-522762240)*A^6*P^3 + 133024320*A^8*P^2) + ((-15519504)*A^10*P + 676039*A^12)))

theorem radial12m0_eq (A p : ℝ) (hp : 0 < p) :
    p^12 * amp12m0 (A/(4*p)) =
      radial12m0 A (2*p^2) / 17179869184 := by
  simp only [radial12m0, amp12m0]
  field_simp; ring

def radial12m2 (A P : ℝ) := (((-295206912)*P^5 + (2767564800*A^2*P^4 + (-3920716800)*A^4*P^3)) + (1862340480*A^6*P^2 + ((-349188840)*A^8*P + 22309287*A^10)))

theorem radial12m2_eq (A p : ℝ) (hp : 0 < p) :
    p^10 * amp12m2 (A/(4*p)) =
      radial12m2 A (2*p^2) / 268435456 := by
  simp only [radial12m2, amp12m2]
  field_simp; ring

def radial12m4 (A P : ℝ) := ((2767564800*P^4 + (-23524300800)*A^2*P^3) + (27935107200*A^4*P^2 + ((-9777287520)*A^6*P + 1003917915*A^8)))

theorem radial12m4_eq (A p : ℝ) (hp : 0 < p) :
    p^8 * amp12m4 (A/(4*p)) =
      radial12m4 A (2*p^2) / 8388608 := by
  simp only [radial12m4, amp12m4]
  field_simp; ring

def radial12m6 (A P : ℝ) := (((-5881075200)*P^3 + 41902660800*A^2*P^2) + ((-36664828200)*A^4*P + 7027425405*A^6))

theorem radial12m6_eq (A p : ℝ) (hp : 0 < p) :
    p^6 * amp12m6 (A/(4*p)) =
      radial12m6 A (2*p^2) / 65536 := by
  simp only [radial12m6, amp12m6]
  field_simp; ring

def radial12m8 (A P : ℝ) := (41902660800*P^2 + ((-219988969200)*A^2*P + 105411381075*A^4))

theorem radial12m8_eq (A p : ℝ) (hp : 0 < p) :
    p^4 * amp12m8 (A/(4*p)) =
      radial12m8 A (2*p^2) / 2048 := by
  simp only [radial12m8, amp12m8]
  field_simp; ring

def radial12m10 (A P : ℝ) := ((-109994484600)*P + 316234143225*A^2)

theorem radial12m10_eq (A p : ℝ) (hp : 0 < p) :
    p^2 * amp12m10 (A/(4*p)) =
      radial12m10 A (2*p^2) / 32 := by
  simp only [radial12m10, amp12m10]
  field_simp; ring

def radial12m12 (A P : ℝ) := 316234143225

theorem radial12m12_eq (A p : ℝ) (_hp : 0 < p) :
    p^0 * amp12m12 (A/(4*p)) =
      radial12m12 A (2*p^2) / 1 := by
  simp only [radial12m12, amp12m12]
  field_simp; ring

def radial13m0 (A P : ℝ) := ((787218432*A*P^6 + ((-2952069120)*A^3*P^5 + 3136573440*A^5*P^4)) + (((-1418926080)*A^7*P^3 + 310390080*A^9*P^2) + ((-32449872)*A^11*P + 1300075*A^13)))

theorem radial13m0_eq (A p : ℝ) (hp : 0 < p) :
    p^13 * amp13m0 (A/(4*p)) =
      radial13m0 A (2*p^2) / 68719476736 := by
  simp only [radial13m0, amp13m0]
  field_simp; ring

def radial13m2 (A P : ℝ) := (((-4428103680)*A*P^5 + (15682867200*A^3*P^4 + (-14898723840)*A^5*P^3)) + (5587021440*A^7*P^2 + ((-892371480)*A^9*P + 50702925*A^11)))

theorem radial13m2_eq (A p : ℝ) (hp : 0 < p) :
    p^11 * amp13m2 (A/(4*p)) =
      radial13m2 A (2*p^2) / 1073741824 := by
  simp only [radial13m2, amp13m2]
  field_simp; ring

def radial13m4 (A P : ℝ) := ((47048601600*A*P^4 + (-148987238400)*A^3*P^3) + (117327450240*A^5*P^2 + ((-32125373280)*A^7*P + 2788660875*A^9)))

theorem radial13m4_eq (A p : ℝ) (hp : 0 < p) :
    p^9 * amp13m4 (A/(4*p)) =
      radial13m4 A (2*p^2) / 33554432 := by
  simp only [radial13m4, amp13m4]
  field_simp; ring

def radial13m6 (A P : ℝ) := (((-111740428800)*A*P^3 + 293318625600*A^3*P^2) + ((-168658209720)*A^5*P + 25097947875*A^7))

theorem radial13m6_eq (A p : ℝ) (hp : 0 < p) :
    p^7 * amp13m6 (A/(4*p)) =
      radial13m6 A (2*p^2) / 262144 := by
  simp only [radial13m6, amp13m6]
  field_simp; ring

def radial13m8 (A P : ℝ) := (879955876800*A*P^2 + ((-1686582097200)*A^3*P + 527056905375*A^5))

theorem radial13m8_eq (A p : ℝ) (hp : 0 < p) :
    p^5 * amp13m8 (A/(4*p)) =
      radial13m8 A (2*p^2) / 8192 := by
  simp only [radial13m8, amp13m8]
  field_simp; ring

def radial13m10 (A P : ℝ) := ((-2529873145800)*A*P + 2635284526875*A^3)

theorem radial13m10_eq (A p : ℝ) (hp : 0 < p) :
    p^3 * amp13m10 (A/(4*p)) =
      radial13m10 A (2*p^2) / 128 := by
  simp only [radial13m10, amp13m10]
  field_simp; ring

def radial13m12 (A P : ℝ) := 7905853580625*A

theorem radial13m12_eq (A p : ℝ) (hp : 0 < p) :
    p^1 * amp13m12 (A/(4*p)) =
      radial13m12 A (2*p^2) / 4 := by
  simp only [radial13m12, amp13m12]
  field_simp <;> ring

def radial14m0 (A P : ℝ) := ((((-899678208)*P^7 + 11808276480*A^2*P^6) + ((-25092587520)*A^4*P^5 + 19864965120*A^6*P^4)) + (((-7449361920)*A^8*P^3 + 1427794368*A^10*P^2) + ((-135207800)*A^12*P + 5014575*A^14)))

theorem radial14m0_eq (A p : ℝ) (hp : 0 < p) :
    p^14 * amp14m0 (A/(4*p)) =
      radial14m0 A (2*p^2) / 549755813888 := by
  simp only [radial14m0, amp14m0]
  field_simp; ring

def radial14m2 (A P : ℝ) := ((11808276480*P^6 + ((-150555525120)*A^2*P^5 + 297974476800*A^4*P^4)) + (((-208582133760)*A^6*P^3 + 64250746560*A^8*P^2) + ((-8923714800)*A^10*P + 456326325*A^12)))

theorem radial14m2_eq (A p : ℝ) (hp : 0 < p) :
    p^12 * amp14m2 (A/(4*p)) =
      radial14m2 A (2*p^2) / 17179869184 := by
  simp only [radial14m2, amp14m2]
  field_simp; ring

def radial14m4 (A P : ℝ) := (((-75277762560)*P^5 + (893923430400*A^2*P^4 + (-1564366003200)*A^4*P^3)) + (899510451840*A^6*P^2 + ((-200783583000)*A^8*P + 15058768725*A^10)))

theorem radial14m4_eq (A p : ℝ) (hp : 0 < p) :
    p^10 * amp14m4 (A/(4*p)) =
      radial14m4 A (2*p^2) / 268435456 := by
  simp only [radial14m4, amp14m4]
  field_simp; ring

def radial14m6 (A P : ℝ) := ((893923430400*P^4 + (-9386196019200)*A^2*P^3) + (13492656777600*A^4*P^2 + ((-5621940324000)*A^6*P + 677644592625*A^8)))

theorem radial14m6_eq (A p : ℝ) (hp : 0 < p) :
    p^8 * amp14m6 (A/(4*p)) =
      radial14m6 A (2*p^2) / 8388608 := by
  simp only [radial14m6, amp14m6]
  field_simp; ring

def radial14m8 (A P : ℝ) := (((-2346549004800)*P^3 + 20238985166400*A^2*P^2) + ((-21082276215000)*A^4*P + 4743512148375*A^6))

theorem radial14m8_eq (A p : ℝ) (hp : 0 < p) :
    p^6 * amp14m8 (A/(4*p)) =
      radial14m8 A (2*p^2) / 65536 := by
  simp only [radial14m8, amp14m8]
  field_simp; ring

def radial14m10 (A P : ℝ) := (20238985166400*P^2 + ((-126493657290000)*A^2*P + 71152682225625*A^4))

theorem radial14m10_eq (A p : ℝ) (hp : 0 < p) :
    p^4 * amp14m10 (A/(4*p)) =
      radial14m10 A (2*p^2) / 2048 := by
  simp only [radial14m10, amp14m10]
  field_simp; ring

def radial14m12 (A P : ℝ) := ((-63246828645000)*P + 213458046676875*A^2)

theorem radial14m12_eq (A p : ℝ) (hp : 0 < p) :
    p^2 * amp14m12 (A/(4*p)) =
      radial14m12 A (2*p^2) / 32 := by
  simp only [radial14m12, amp14m12]
  field_simp; ring

def radial14m14 (A P : ℝ) := 213458046676875

theorem radial14m14_eq (A p : ℝ) (_hp : 0 < p) :
    p^0 * amp14m14 (A/(4*p)) =
      radial14m14 A (2*p^2) / 1 := by
  simp only [radial14m14, amp14m14]
  field_simp; ring

end T22.Force
