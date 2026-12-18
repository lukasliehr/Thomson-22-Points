import T22.ForceKronecker
import T22.ForceRadials

open T22.Force.Poly

open scoped RealInnerProductSpace
noncomputable section
namespace T22.Force

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


namespace Exact
def x : Expr := .var 0
def y : Expr := .var 1
def t : Expr := .var 2

def A := Expr.lit 4 + -(x^2) + -(y^2)
def B := y^2 + -(x^2)
def P := Expr.lit 1 + t
def Q := Expr.lit 1 + -t
def X := P*B^2
def W := Q*(Expr.lit 8*P + -(A^2))

def eWave0 : Expr := (Expr.lit 1)

theorem eWave0_eq (u v z : ℝ) :
    eWave0.value u v z = wave0 (X.value u v z) (W.value u v z) := by
  simp only [eWave0, wave0, Expr.v_lit]


def eWave2 : Expr := ((Expr.lit 2)*X + (-(Expr.lit 1))*W)

theorem eWave2_eq (u v z : ℝ) :
    eWave2.value u v z = wave2 (X.value u v z) (W.value u v z) := by
  simp only [eWave2, wave2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit]
  ring

def eWave4 : Expr := ((Expr.lit 8)*X^2 + ((-(Expr.lit 8))*X*W + (Expr.lit 1)*W^2))

theorem eWave4_eq (u v z : ℝ) :
    eWave4.value u v z = wave4 (X.value u v z) (W.value u v z) := by
  simp only [eWave4, wave4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eWave6 : Expr := (((Expr.lit 32)*X^3 + (-(Expr.lit 48))*X^2*W) + ((Expr.lit 18)*X*W^2 + (-(Expr.lit 1))*W^3))

theorem eWave6_eq (u v z : ℝ) :
    eWave6.value u v z = wave6 (X.value u v z) (W.value u v z) := by
  simp only [eWave6, wave6, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eWave8 : Expr := (((Expr.lit 128)*X^4 + (-(Expr.lit 256))*X^3*W) + ((Expr.lit 160)*X^2*W^2 + ((-(Expr.lit 32))*X*W^3 + (Expr.lit 1)*W^4)))

theorem eWave8_eq (u v z : ℝ) :
    eWave8.value u v z = wave8 (X.value u v z) (W.value u v z) := by
  simp only [eWave8, wave8, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eWave10 : Expr := (((Expr.lit 512)*X^5 + ((-(Expr.lit 1280))*X^4*W + (Expr.lit 1120)*X^3*W^2)) + ((-(Expr.lit 400))*X^2*W^3 + ((Expr.lit 50)*X*W^4 + (-(Expr.lit 1))*W^5)))

theorem eWave10_eq (u v z : ℝ) :
    eWave10.value u v z = wave10 (X.value u v z) (W.value u v z) := by
  simp only [eWave10, wave10, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eWave12 : Expr := (((Expr.lit 2048)*X^6 + ((-(Expr.lit 6144))*X^5*W + (Expr.lit 6912)*X^4*W^2)) + (((-(Expr.lit 3584))*X^3*W^3 + (Expr.lit 840)*X^2*W^4) + ((-(Expr.lit 72))*X*W^5 + (Expr.lit 1)*W^6)))

theorem eWave12_eq (u v z : ℝ) :
    eWave12.value u v z = wave12 (X.value u v z) (W.value u v z) := by
  simp only [eWave12, wave12, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eWave14 : Expr := ((((Expr.lit 8192)*X^7 + (-(Expr.lit 28672))*X^6*W) + ((Expr.lit 39424)*X^5*W^2 + (-(Expr.lit 26880))*X^4*W^3)) + (((Expr.lit 9408)*X^3*W^4 + (-(Expr.lit 1568))*X^2*W^5) + ((Expr.lit 98)*X*W^6 + (-(Expr.lit 1))*W^7)))

theorem eWave14_eq (u v z : ℝ) :
    eWave14.value u v z = wave14 (X.value u v z) (W.value u v z) := by
  simp only [eWave14, wave14, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad1m0 : Expr := (Expr.lit 1)*A

theorem eRad1m0_eq (u v z : ℝ) :
    eRad1m0.value u v z = radial1m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad1m0, radial1m0, Expr.v_mul, Expr.v_lit]
  ring

def eRad2m0 : Expr := ((-(Expr.lit 8))*P + (Expr.lit 3)*A^2)

theorem eRad2m0_eq (u v z : ℝ) :
    eRad2m0.value u v z = radial2m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad2m0, radial2m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad2m2 : Expr := (Expr.lit 3)

theorem eRad2m2_eq (u v z : ℝ) :
    eRad2m2.value u v z = radial2m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad2m2, radial2m2, Expr.v_lit]


def eRad3m0 : Expr := ((-(Expr.lit 24))*A*P + (Expr.lit 5)*A^3)

theorem eRad3m0_eq (u v z : ℝ) :
    eRad3m0.value u v z = radial3m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad3m0, radial3m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad3m2 : Expr := (Expr.lit 15)*A

theorem eRad3m2_eq (u v z : ℝ) :
    eRad3m2.value u v z = radial3m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad3m2, radial3m2, Expr.v_mul, Expr.v_lit]
  ring

def eRad4m0 : Expr := ((Expr.lit 192)*P^2 + ((-(Expr.lit 240))*A^2*P + (Expr.lit 35)*A^4))

theorem eRad4m0_eq (u v z : ℝ) :
    eRad4m0.value u v z = radial4m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad4m0, radial4m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad4m2 : Expr := ((-(Expr.lit 120))*P + (Expr.lit 105)*A^2)

theorem eRad4m2_eq (u v z : ℝ) :
    eRad4m2.value u v z = radial4m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad4m2, radial4m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad4m4 : Expr := (Expr.lit 105)

theorem eRad4m4_eq (u v z : ℝ) :
    eRad4m4.value u v z = radial4m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad4m4, radial4m4, Expr.v_lit]


def eRad5m0 : Expr := ((Expr.lit 960)*A*P^2 + ((-(Expr.lit 560))*A^3*P + (Expr.lit 63)*A^5))

theorem eRad5m0_eq (u v z : ℝ) :
    eRad5m0.value u v z = radial5m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad5m0, radial5m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad5m2 : Expr := ((-(Expr.lit 840))*A*P + (Expr.lit 315)*A^3)

theorem eRad5m2_eq (u v z : ℝ) :
    eRad5m2.value u v z = radial5m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad5m2, radial5m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad5m4 : Expr := (Expr.lit 945)*A

theorem eRad5m4_eq (u v z : ℝ) :
    eRad5m4.value u v z = radial5m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad5m4, radial5m4, Expr.v_mul, Expr.v_lit]
  ring

def eRad6m0 : Expr := (((-(Expr.lit 2560))*P^3 + (Expr.lit 6720)*A^2*P^2) + ((-(Expr.lit 2520))*A^4*P + (Expr.lit 231)*A^6))

theorem eRad6m0_eq (u v z : ℝ) :
    eRad6m0.value u v z = radial6m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad6m0, radial6m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad6m2 : Expr := ((Expr.lit 6720)*P^2 + ((-(Expr.lit 15120))*A^2*P + (Expr.lit 3465)*A^4))

theorem eRad6m2_eq (u v z : ℝ) :
    eRad6m2.value u v z = radial6m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad6m2, radial6m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad6m4 : Expr := ((-(Expr.lit 7560))*P + (Expr.lit 10395)*A^2)

theorem eRad6m4_eq (u v z : ℝ) :
    eRad6m4.value u v z = radial6m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad6m4, radial6m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad6m6 : Expr := (Expr.lit 10395)

theorem eRad6m6_eq (u v z : ℝ) :
    eRad6m6.value u v z = radial6m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad6m6, radial6m6, Expr.v_lit]


def eRad7m0 : Expr := (((-(Expr.lit 17920))*A*P^3 + (Expr.lit 20160)*A^3*P^2) + ((-(Expr.lit 5544))*A^5*P + (Expr.lit 429)*A^7))

theorem eRad7m0_eq (u v z : ℝ) :
    eRad7m0.value u v z = radial7m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad7m0, radial7m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad7m2 : Expr := ((Expr.lit 60480)*A*P^2 + ((-(Expr.lit 55440))*A^3*P + (Expr.lit 9009)*A^5))

theorem eRad7m2_eq (u v z : ℝ) :
    eRad7m2.value u v z = radial7m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad7m2, radial7m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad7m4 : Expr := ((-(Expr.lit 83160))*A*P + (Expr.lit 45045)*A^3)

theorem eRad7m4_eq (u v z : ℝ) :
    eRad7m4.value u v z = radial7m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad7m4, radial7m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad7m6 : Expr := (Expr.lit 135135)*A

theorem eRad7m6_eq (u v z : ℝ) :
    eRad7m6.value u v z = radial7m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad7m6, radial7m6, Expr.v_mul, Expr.v_lit]
  ring

def eRad8m0 : Expr := (((Expr.lit 143360)*P^4 + (-(Expr.lit 645120))*A^2*P^3) + ((Expr.lit 443520)*A^4*P^2 + ((-(Expr.lit 96096))*A^6*P + (Expr.lit 6435)*A^8)))

theorem eRad8m0_eq (u v z : ℝ) :
    eRad8m0.value u v z = radial8m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad8m0, radial8m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad8m2 : Expr := (((-(Expr.lit 161280))*P^3 + (Expr.lit 665280)*A^2*P^2) + ((-(Expr.lit 360360))*A^4*P + (Expr.lit 45045)*A^6))

theorem eRad8m2_eq (u v z : ℝ) :
    eRad8m2.value u v z = radial8m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad8m2, radial8m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad8m4 : Expr := ((Expr.lit 665280)*P^2 + ((-(Expr.lit 2162160))*A^2*P + (Expr.lit 675675)*A^4))

theorem eRad8m4_eq (u v z : ℝ) :
    eRad8m4.value u v z = radial8m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad8m4, radial8m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad8m6 : Expr := ((-(Expr.lit 1081080))*P + (Expr.lit 2027025)*A^2)

theorem eRad8m6_eq (u v z : ℝ) :
    eRad8m6.value u v z = radial8m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad8m6, radial8m6, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad8m8 : Expr := (Expr.lit 2027025)

theorem eRad8m8_eq (u v z : ℝ) :
    eRad8m8.value u v z = radial8m8 (A.value u v z) (P.value u v z) := by
  simp only [eRad8m8, radial8m8, Expr.v_lit]


def eRad10m0 : Expr := (((-(Expr.lit 2064384))*P^5 + ((Expr.lit 14192640)*A^2*P^4 + (-(Expr.lit 15375360))*A^4*P^3)) + ((Expr.lit 5765760)*A^6*P^2 + ((-(Expr.lit 875160))*A^8*P + (Expr.lit 46189)*A^10)))

theorem eRad10m0_eq (u v z : ℝ) :
    eRad10m0.value u v z = radial10m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad10m0, radial10m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad10m2 : Expr := (((Expr.lit 14192640)*P^4 + (-(Expr.lit 92252160))*A^2*P^3) + ((Expr.lit 86486400)*A^4*P^2 + ((-(Expr.lit 24504480))*A^6*P + (Expr.lit 2078505)*A^8)))

theorem eRad10m2_eq (u v z : ℝ) :
    eRad10m2.value u v z = radial10m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad10m2, radial10m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad10m4 : Expr := (((-(Expr.lit 23063040))*P^3 + (Expr.lit 129729600)*A^2*P^2) + ((-(Expr.lit 91891800))*A^4*P + (Expr.lit 14549535)*A^6))

theorem eRad10m4_eq (u v z : ℝ) :
    eRad10m4.value u v z = radial10m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad10m4, radial10m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad10m6 : Expr := ((Expr.lit 129729600)*P^2 + ((-(Expr.lit 551350800))*A^2*P + (Expr.lit 218243025)*A^4))

theorem eRad10m6_eq (u v z : ℝ) :
    eRad10m6.value u v z = radial10m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad10m6, radial10m6, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad10m8 : Expr := ((-(Expr.lit 275675400))*P + (Expr.lit 654729075)*A^2)

theorem eRad10m8_eq (u v z : ℝ) :
    eRad10m8.value u v z = radial10m8 (A.value u v z) (P.value u v z) := by
  simp only [eRad10m8, radial10m8, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad10m10 : Expr := (Expr.lit 654729075)

theorem eRad10m10_eq (u v z : ℝ) :
    eRad10m10.value u v z = radial10m10 (A.value u v z) (P.value u v z) := by
  simp only [eRad10m10, radial10m10, Expr.v_lit]


def eRad11m0 : Expr := (((-(Expr.lit 22708224))*A*P^5 + ((Expr.lit 61501440)*A^3*P^4 + (-(Expr.lit 46126080))*A^5*P^3)) + ((Expr.lit 14002560)*A^7*P^2 + ((-(Expr.lit 1847560))*A^9*P + (Expr.lit 88179)*A^11)))

theorem eRad11m0_eq (u v z : ℝ) :
    eRad11m0.value u v z = radial11m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad11m0, radial11m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad11m2 : Expr := (((Expr.lit 184504320)*A*P^4 + (-(Expr.lit 461260800))*A^3*P^3) + ((Expr.lit 294053760)*A^5*P^2 + ((-(Expr.lit 66512160))*A^7*P + (Expr.lit 4849845)*A^9)))

theorem eRad11m2_eq (u v z : ℝ) :
    eRad11m2.value u v z = radial11m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad11m2, radial11m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad11m4 : Expr := (((-(Expr.lit 345945600))*A*P^3 + (Expr.lit 735134400)*A^3*P^2) + ((-(Expr.lit 349188840))*A^5*P + (Expr.lit 43648605)*A^7))

theorem eRad11m4_eq (u v z : ℝ) :
    eRad11m4.value u v z = radial11m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad11m4, radial11m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad11m6 : Expr := ((Expr.lit 2205403200)*A*P^2 + ((-(Expr.lit 3491888400))*A^3*P + (Expr.lit 916620705)*A^5))

theorem eRad11m6_eq (u v z : ℝ) :
    eRad11m6.value u v z = radial11m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad11m6, radial11m6, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad11m8 : Expr := ((-(Expr.lit 5237832600))*A*P + (Expr.lit 4583103525)*A^3)

theorem eRad11m8_eq (u v z : ℝ) :
    eRad11m8.value u v z = radial11m8 (A.value u v z) (P.value u v z) := by
  simp only [eRad11m8, radial11m8, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad11m10 : Expr := (Expr.lit 13749310575)*A

theorem eRad11m10_eq (u v z : ℝ) :
    eRad11m10.value u v z = radial11m10 (A.value u v z) (P.value u v z) := by
  simp only [eRad11m10, radial11m10, Expr.v_mul, Expr.v_lit]
  ring

def eRad12m0 : Expr := (((Expr.lit 60555264)*P^6 + ((-(Expr.lit 590413824))*A^2*P^5 + (Expr.lit 922521600)*A^4*P^4)) + (((-(Expr.lit 522762240))*A^6*P^3 + (Expr.lit 133024320)*A^8*P^2) + ((-(Expr.lit 15519504))*A^10*P + (Expr.lit 676039)*A^12)))

theorem eRad12m0_eq (u v z : ℝ) :
    eRad12m0.value u v z = radial12m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad12m0, radial12m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad12m2 : Expr := (((-(Expr.lit 295206912))*P^5 + ((Expr.lit 2767564800)*A^2*P^4 + (-(Expr.lit 3920716800))*A^4*P^3)) + ((Expr.lit 1862340480)*A^6*P^2 + ((-(Expr.lit 349188840))*A^8*P + (Expr.lit 22309287)*A^10)))

theorem eRad12m2_eq (u v z : ℝ) :
    eRad12m2.value u v z = radial12m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad12m2, radial12m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad12m4 : Expr := (((Expr.lit 2767564800)*P^4 + (-(Expr.lit 23524300800))*A^2*P^3) + ((Expr.lit 27935107200)*A^4*P^2 + ((-(Expr.lit 9777287520))*A^6*P + (Expr.lit 1003917915)*A^8)))

theorem eRad12m4_eq (u v z : ℝ) :
    eRad12m4.value u v z = radial12m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad12m4, radial12m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad12m6 : Expr := (((-(Expr.lit 5881075200))*P^3 + (Expr.lit 41902660800)*A^2*P^2) + ((-(Expr.lit 36664828200))*A^4*P + (Expr.lit 7027425405)*A^6))

theorem eRad12m6_eq (u v z : ℝ) :
    eRad12m6.value u v z = radial12m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad12m6, radial12m6, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad12m8 : Expr := ((Expr.lit 41902660800)*P^2 + ((-(Expr.lit 219988969200))*A^2*P + (Expr.lit 105411381075)*A^4))

theorem eRad12m8_eq (u v z : ℝ) :
    eRad12m8.value u v z = radial12m8 (A.value u v z) (P.value u v z) := by
  simp only [eRad12m8, radial12m8, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad12m10 : Expr := ((-(Expr.lit 109994484600))*P + (Expr.lit 316234143225)*A^2)

theorem eRad12m10_eq (u v z : ℝ) :
    eRad12m10.value u v z = radial12m10 (A.value u v z) (P.value u v z) := by
  simp only [eRad12m10, radial12m10, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad12m12 : Expr := (Expr.lit 316234143225)

theorem eRad12m12_eq (u v z : ℝ) :
    eRad12m12.value u v z = radial12m12 (A.value u v z) (P.value u v z) := by
  simp only [eRad12m12, radial12m12, Expr.v_lit]


def eRad13m0 : Expr := (((Expr.lit 787218432)*A*P^6 + ((-(Expr.lit 2952069120))*A^3*P^5 + (Expr.lit 3136573440)*A^5*P^4)) + (((-(Expr.lit 1418926080))*A^7*P^3 + (Expr.lit 310390080)*A^9*P^2) + ((-(Expr.lit 32449872))*A^11*P + (Expr.lit 1300075)*A^13)))

theorem eRad13m0_eq (u v z : ℝ) :
    eRad13m0.value u v z = radial13m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad13m0, radial13m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad13m2 : Expr := (((-(Expr.lit 4428103680))*A*P^5 + ((Expr.lit 15682867200)*A^3*P^4 + (-(Expr.lit 14898723840))*A^5*P^3)) + ((Expr.lit 5587021440)*A^7*P^2 + ((-(Expr.lit 892371480))*A^9*P + (Expr.lit 50702925)*A^11)))

theorem eRad13m2_eq (u v z : ℝ) :
    eRad13m2.value u v z = radial13m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad13m2, radial13m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad13m4 : Expr := (((Expr.lit 47048601600)*A*P^4 + (-(Expr.lit 148987238400))*A^3*P^3) + ((Expr.lit 117327450240)*A^5*P^2 + ((-(Expr.lit 32125373280))*A^7*P + (Expr.lit 2788660875)*A^9)))

theorem eRad13m4_eq (u v z : ℝ) :
    eRad13m4.value u v z = radial13m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad13m4, radial13m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad13m6 : Expr := (((-(Expr.lit 111740428800))*A*P^3 + (Expr.lit 293318625600)*A^3*P^2) + ((-(Expr.lit 168658209720))*A^5*P + (Expr.lit 25097947875)*A^7))

theorem eRad13m6_eq (u v z : ℝ) :
    eRad13m6.value u v z = radial13m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad13m6, radial13m6, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad13m8 : Expr := ((Expr.lit 879955876800)*A*P^2 + ((-(Expr.lit 1686582097200))*A^3*P + (Expr.lit 527056905375)*A^5))

theorem eRad13m8_eq (u v z : ℝ) :
    eRad13m8.value u v z = radial13m8 (A.value u v z) (P.value u v z) := by
  simp only [eRad13m8, radial13m8, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad13m10 : Expr := ((-(Expr.lit 2529873145800))*A*P + (Expr.lit 2635284526875)*A^3)

theorem eRad13m10_eq (u v z : ℝ) :
    eRad13m10.value u v z = radial13m10 (A.value u v z) (P.value u v z) := by
  simp only [eRad13m10, radial13m10, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad13m12 : Expr := (Expr.lit 7905853580625)*A

theorem eRad13m12_eq (u v z : ℝ) :
    eRad13m12.value u v z = radial13m12 (A.value u v z) (P.value u v z) := by
  simp only [eRad13m12, radial13m12, Expr.v_mul, Expr.v_lit]
  ring

def eRad14m0 : Expr := ((((-(Expr.lit 899678208))*P^7 + (Expr.lit 11808276480)*A^2*P^6) + ((-(Expr.lit 25092587520))*A^4*P^5 + (Expr.lit 19864965120)*A^6*P^4)) + (((-(Expr.lit 7449361920))*A^8*P^3 + (Expr.lit 1427794368)*A^10*P^2) + ((-(Expr.lit 135207800))*A^12*P + (Expr.lit 5014575)*A^14)))

theorem eRad14m0_eq (u v z : ℝ) :
    eRad14m0.value u v z = radial14m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad14m0, radial14m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad14m2 : Expr := (((Expr.lit 11808276480)*P^6 + ((-(Expr.lit 150555525120))*A^2*P^5 + (Expr.lit 297974476800)*A^4*P^4)) + (((-(Expr.lit 208582133760))*A^6*P^3 + (Expr.lit 64250746560)*A^8*P^2) + ((-(Expr.lit 8923714800))*A^10*P + (Expr.lit 456326325)*A^12)))

theorem eRad14m2_eq (u v z : ℝ) :
    eRad14m2.value u v z = radial14m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad14m2, radial14m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad14m4 : Expr := (((-(Expr.lit 75277762560))*P^5 + ((Expr.lit 893923430400)*A^2*P^4 + (-(Expr.lit 1564366003200))*A^4*P^3)) + ((Expr.lit 899510451840)*A^6*P^2 + ((-(Expr.lit 200783583000))*A^8*P + (Expr.lit 15058768725)*A^10)))

theorem eRad14m4_eq (u v z : ℝ) :
    eRad14m4.value u v z = radial14m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad14m4, radial14m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad14m6 : Expr := (((Expr.lit 893923430400)*P^4 + (-(Expr.lit 9386196019200))*A^2*P^3) + ((Expr.lit 13492656777600)*A^4*P^2 + ((-(Expr.lit 5621940324000))*A^6*P + (Expr.lit 677644592625)*A^8)))

theorem eRad14m6_eq (u v z : ℝ) :
    eRad14m6.value u v z = radial14m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad14m6, radial14m6, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad14m8 : Expr := (((-(Expr.lit 2346549004800))*P^3 + (Expr.lit 20238985166400)*A^2*P^2) + ((-(Expr.lit 21082276215000))*A^4*P + (Expr.lit 4743512148375)*A^6))

theorem eRad14m8_eq (u v z : ℝ) :
    eRad14m8.value u v z = radial14m8 (A.value u v z) (P.value u v z) := by
  simp only [eRad14m8, radial14m8, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad14m10 : Expr := ((Expr.lit 20238985166400)*P^2 + ((-(Expr.lit 126493657290000))*A^2*P + (Expr.lit 71152682225625)*A^4))

theorem eRad14m10_eq (u v z : ℝ) :
    eRad14m10.value u v z = radial14m10 (A.value u v z) (P.value u v z) := by
  simp only [eRad14m10, radial14m10, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad14m12 : Expr := ((-(Expr.lit 63246828645000))*P + (Expr.lit 213458046676875)*A^2)

theorem eRad14m12_eq (u v z : ℝ) :
    eRad14m12.value u v z = radial14m12 (A.value u v z) (P.value u v z) := by
  simp only [eRad14m12, radial14m12, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad14m14 : Expr := (Expr.lit 213458046676875)

theorem eRad14m14_eq (u v z : ℝ) :
    eRad14m14.value u v z = radial14m14 (A.value u v z) (P.value u v z) := by
  simp only [eRad14m14, radial14m14, Expr.v_lit]


end Exact
end T22.Force
