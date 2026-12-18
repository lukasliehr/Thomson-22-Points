import T22.PriceData
import T22.Price

/-! Exact conversion from the inner-product endpoints in the proof
to outward-rounded chord endpoints in the shared price table. -/
noncomputable section
namespace T22.Price.Lanes
open T22.Price.Basis
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def Encloses (z : TypeKey) : Prop :=
  let b := shared z.index
  0 ≤ (hi b:ℝ) ∧ (lo b:ℝ)^2 ≤ (10^9:ℝ)^2 * (2-2*z.upper) ∧
  (10^9:ℝ)^2 * (2-2*z.lower) ≤ (hi b:ℝ)^2

theorem bounds0 : Encloses ⟨true,2,0,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨true,2,0,false⟩)) = 640312423 := rfl
  have hhi : hi (shared (TypeKey.index ⟨true,2,0,false⟩)) = 1024695077 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds1 : Encloses ⟨true,2,1,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨true,2,1,false⟩)) = 640312423 := rfl
  have hhi : hi (shared (TypeKey.index ⟨true,2,1,false⟩)) = 984885781 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds2 : Encloses ⟨true,2,2,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨true,2,2,false⟩)) = 640312423 := rfl
  have hhi : hi (shared (TypeKey.index ⟨true,2,2,false⟩)) = 864869933 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds3 : Encloses ⟨true,2,0,true⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨true,2,0,true⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨true,2,0,true⟩)) = 1153275336 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds4 : Encloses ⟨false,0,0,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,0,0,false⟩)) = 1330413469 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,0,0,false⟩)) = 2000000001 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds5 : Encloses ⟨false,1,0,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,1,0,false⟩)) = 1063014581 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,1,0,false⟩)) = 1759971591 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds6 : Encloses ⟨false,1,1,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,1,1,false⟩)) = 1330413469 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,1,1,false⟩)) = 1884451899 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds7 : Encloses ⟨false,2,0,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,2,0,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,2,0,false⟩)) = 1730441843 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds8 : Encloses ⟨false,2,1,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,2,1,false⟩)) = 1063014581 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,2,1,false⟩)) = 1759971591 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds9 : Encloses ⟨false,2,2,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,2,2,false⟩)) = 1330413469 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,2,2,false⟩)) = 1870801583 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds10 : Encloses ⟨false,3,0,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,3,0,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,3,0,false⟩)) = 1718904653 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds11 : Encloses ⟨false,3,1,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,3,1,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,3,1,false⟩)) = 1730441843 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds12 : Encloses ⟨false,3,2,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,3,2,false⟩)) = 1063014581 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,3,2,false⟩)) = 1759971591 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds13 : Encloses ⟨false,3,3,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,3,3,false⟩)) = 1330413469 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,3,3,false⟩)) = 1865504463 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds14 : Encloses ⟨false,4,0,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,4,0,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,4,0,false⟩)) = 1712755173 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds15 : Encloses ⟨false,4,1,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,4,1,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,4,1,false⟩)) = 1718904653 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds16 : Encloses ⟨false,4,2,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,4,2,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,4,2,false⟩)) = 1730441843 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds17 : Encloses ⟨false,4,3,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,4,3,false⟩)) = 1063014581 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,4,3,false⟩)) = 1759971591 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds18 : Encloses ⟨false,4,4,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,4,4,false⟩)) = 1330413469 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,4,4,false⟩)) = 1862689391 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds19 : Encloses ⟨false,5,0,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,5,0,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,5,0,false⟩)) = 1708933746 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds20 : Encloses ⟨false,5,1,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,5,1,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,5,1,false⟩)) = 1712755173 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds21 : Encloses ⟨false,5,2,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,5,2,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,5,2,false⟩)) = 1718904653 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds22 : Encloses ⟨false,5,3,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,5,3,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,5,3,false⟩)) = 1730441843 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds23 : Encloses ⟨false,5,4,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,5,4,false⟩)) = 1063014581 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,5,4,false⟩)) = 1759971591 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds24 : Encloses ⟨false,5,5,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,5,5,false⟩)) = 1330413469 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,5,5,false⟩)) = 1860942988 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds25 : Encloses ⟨false,6,0,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,6,0,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,6,0,false⟩)) = 1706328746 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds26 : Encloses ⟨false,6,1,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,6,1,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,6,1,false⟩)) = 1708933746 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds27 : Encloses ⟨false,6,2,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,6,2,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,6,2,false⟩)) = 1712755173 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds28 : Encloses ⟨false,6,3,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,6,3,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,6,3,false⟩)) = 1718904653 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds29 : Encloses ⟨false,6,4,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,6,4,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,6,4,false⟩)) = 1730441843 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds30 : Encloses ⟨false,6,5,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,6,5,false⟩)) = 1063014581 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,6,5,false⟩)) = 1759971591 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds31 : Encloses ⟨false,6,6,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,6,6,false⟩)) = 1330413469 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,6,6,false⟩)) = 1859753793 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds32 : Encloses ⟨false,7,0,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,7,0,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,7,0,false⟩)) = 1704439102 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds33 : Encloses ⟨false,7,1,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,7,1,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,7,1,false⟩)) = 1706328746 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds34 : Encloses ⟨false,7,2,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,7,2,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,7,2,false⟩)) = 1708933746 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds35 : Encloses ⟨false,7,3,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,7,3,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,7,3,false⟩)) = 1712755173 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds36 : Encloses ⟨false,7,4,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,7,4,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,7,4,false⟩)) = 1718904653 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds37 : Encloses ⟨false,7,5,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,7,5,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,7,5,false⟩)) = 1730441843 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds38 : Encloses ⟨false,7,6,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,7,6,false⟩)) = 1063014581 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,7,6,false⟩)) = 1759971591 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds39 : Encloses ⟨false,7,7,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,7,7,false⟩)) = 1330413469 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,7,7,false⟩)) = 1858891822 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds40 : Encloses ⟨false,8,0,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,8,0,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,8,0,false⟩)) = 1703005721 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds41 : Encloses ⟨false,8,1,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,8,1,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,8,1,false⟩)) = 1704439102 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds42 : Encloses ⟨false,8,2,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,8,2,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,8,2,false⟩)) = 1706328746 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds43 : Encloses ⟨false,8,3,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,8,3,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,8,3,false⟩)) = 1708933746 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds44 : Encloses ⟨false,8,4,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,8,4,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,8,4,false⟩)) = 1712755173 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds45 : Encloses ⟨false,8,5,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,8,5,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,8,5,false⟩)) = 1718904653 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds46 : Encloses ⟨false,8,6,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,8,6,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,8,6,false⟩)) = 1730441843 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds47 : Encloses ⟨false,8,7,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,8,7,false⟩)) = 1063014581 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,8,7,false⟩)) = 1759971591 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds48 : Encloses ⟨false,8,8,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,8,8,false⟩)) = 1330413469 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,8,8,false⟩)) = 1858238349 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds49 : Encloses ⟨false,9,0,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,9,0,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,9,0,false⟩)) = 1701881153 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds50 : Encloses ⟨false,9,1,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,9,1,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,9,1,false⟩)) = 1703005721 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds51 : Encloses ⟨false,9,2,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,9,2,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,9,2,false⟩)) = 1704439102 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds52 : Encloses ⟨false,9,3,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,9,3,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,9,3,false⟩)) = 1706328746 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds53 : Encloses ⟨false,9,4,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,9,4,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,9,4,false⟩)) = 1708933746 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds54 : Encloses ⟨false,9,5,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,9,5,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,9,5,false⟩)) = 1712755173 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds55 : Encloses ⟨false,9,6,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,9,6,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,9,6,false⟩)) = 1718904653 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds56 : Encloses ⟨false,9,7,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,9,7,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,9,7,false⟩)) = 1730441843 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds57 : Encloses ⟨false,9,8,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,9,8,false⟩)) = 1063014581 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,9,8,false⟩)) = 1759971591 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds58 : Encloses ⟨false,9,9,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,9,9,false⟩)) = 1330413469 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,9,9,false⟩)) = 1857725886 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds59 : Encloses ⟨false,10,0,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,10,0,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,10,0,false⟩)) = 1700975304 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds60 : Encloses ⟨false,10,1,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,10,1,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,10,1,false⟩)) = 1701881153 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds61 : Encloses ⟨false,10,2,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,10,2,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,10,2,false⟩)) = 1703005721 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds62 : Encloses ⟨false,10,3,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,10,3,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,10,3,false⟩)) = 1704439102 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds63 : Encloses ⟨false,10,4,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,10,4,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,10,4,false⟩)) = 1706328746 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds64 : Encloses ⟨false,10,5,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,10,5,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,10,5,false⟩)) = 1708933746 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds65 : Encloses ⟨false,10,6,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,10,6,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,10,6,false⟩)) = 1712755173 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds66 : Encloses ⟨false,10,7,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,10,7,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,10,7,false⟩)) = 1718904653 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds67 : Encloses ⟨false,10,8,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,10,8,false⟩)) = 1024695076 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,10,8,false⟩)) = 1730441843 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds68 : Encloses ⟨false,10,9,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,10,9,false⟩)) = 1063014581 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,10,9,false⟩)) = 1759971591 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

theorem bounds69 : Encloses ⟨false,10,10,false⟩ :=
  have hlo : lo (shared (TypeKey.index ⟨false,10,10,false⟩)) = 1330413469 := rfl
  have hhi : hi (shared (TypeKey.index ⟨false,10,10,false⟩)) = 1857313236 := rfl
  by norm_num [Encloses,hlo,hhi,TypeKey.lower,TypeKey.upper,Price.floor,pathMin]

def catalogue : ℕ → TypeKey
  | 0 => ⟨true,2,0,false⟩
  | 1 => ⟨true,2,1,false⟩
  | 2 => ⟨true,2,2,false⟩
  | 3 => ⟨true,2,0,true⟩
  | 4 => ⟨false,0,0,false⟩
  | 5 => ⟨false,1,0,false⟩
  | 6 => ⟨false,1,1,false⟩
  | 7 => ⟨false,2,0,false⟩
  | 8 => ⟨false,2,1,false⟩
  | 9 => ⟨false,2,2,false⟩
  | 10 => ⟨false,3,0,false⟩
  | 11 => ⟨false,3,1,false⟩
  | 12 => ⟨false,3,2,false⟩
  | 13 => ⟨false,3,3,false⟩
  | 14 => ⟨false,4,0,false⟩
  | 15 => ⟨false,4,1,false⟩
  | 16 => ⟨false,4,2,false⟩
  | 17 => ⟨false,4,3,false⟩
  | 18 => ⟨false,4,4,false⟩
  | 19 => ⟨false,5,0,false⟩
  | 20 => ⟨false,5,1,false⟩
  | 21 => ⟨false,5,2,false⟩
  | 22 => ⟨false,5,3,false⟩
  | 23 => ⟨false,5,4,false⟩
  | 24 => ⟨false,5,5,false⟩
  | 25 => ⟨false,6,0,false⟩
  | 26 => ⟨false,6,1,false⟩
  | 27 => ⟨false,6,2,false⟩
  | 28 => ⟨false,6,3,false⟩
  | 29 => ⟨false,6,4,false⟩
  | 30 => ⟨false,6,5,false⟩
  | 31 => ⟨false,6,6,false⟩
  | 32 => ⟨false,7,0,false⟩
  | 33 => ⟨false,7,1,false⟩
  | 34 => ⟨false,7,2,false⟩
  | 35 => ⟨false,7,3,false⟩
  | 36 => ⟨false,7,4,false⟩
  | 37 => ⟨false,7,5,false⟩
  | 38 => ⟨false,7,6,false⟩
  | 39 => ⟨false,7,7,false⟩
  | 40 => ⟨false,8,0,false⟩
  | 41 => ⟨false,8,1,false⟩
  | 42 => ⟨false,8,2,false⟩
  | 43 => ⟨false,8,3,false⟩
  | 44 => ⟨false,8,4,false⟩
  | 45 => ⟨false,8,5,false⟩
  | 46 => ⟨false,8,6,false⟩
  | 47 => ⟨false,8,7,false⟩
  | 48 => ⟨false,8,8,false⟩
  | 49 => ⟨false,9,0,false⟩
  | 50 => ⟨false,9,1,false⟩
  | 51 => ⟨false,9,2,false⟩
  | 52 => ⟨false,9,3,false⟩
  | 53 => ⟨false,9,4,false⟩
  | 54 => ⟨false,9,5,false⟩
  | 55 => ⟨false,9,6,false⟩
  | 56 => ⟨false,9,7,false⟩
  | 57 => ⟨false,9,8,false⟩
  | 58 => ⟨false,9,9,false⟩
  | 59 => ⟨false,10,0,false⟩
  | 60 => ⟨false,10,1,false⟩
  | 61 => ⟨false,10,2,false⟩
  | 62 => ⟨false,10,3,false⟩
  | 63 => ⟨false,10,4,false⟩
  | 64 => ⟨false,10,5,false⟩
  | 65 => ⟨false,10,6,false⟩
  | 66 => ⟨false,10,7,false⟩
  | 67 => ⟨false,10,8,false⟩
  | 68 => ⟨false,10,9,false⟩
  | 69 => ⟨false,10,10,false⟩
  | _+70 => ⟨true,2,0,false⟩


deriving instance DecidableEq for TypeKey

theorem recover : ∀ (a w : Bool) (c h : Fin 11),
    let z : TypeKey := ⟨a,c,h,w⟩
    z.admissible → catalogue z.index = z := by
  simp only [TypeKey.admissible]
  decide +kernel

theorem byId : ∀ n, Encloses (catalogue n)
  | 0 => bounds0
  | 1 => bounds1
  | 2 => bounds2
  | 3 => bounds3
  | 4 => bounds4
  | 5 => bounds5
  | 6 => bounds6
  | 7 => bounds7
  | 8 => bounds8
  | 9 => bounds9
  | 10 => bounds10
  | 11 => bounds11
  | 12 => bounds12
  | 13 => bounds13
  | 14 => bounds14
  | 15 => bounds15
  | 16 => bounds16
  | 17 => bounds17
  | 18 => bounds18
  | 19 => bounds19
  | 20 => bounds20
  | 21 => bounds21
  | 22 => bounds22
  | 23 => bounds23
  | 24 => bounds24
  | 25 => bounds25
  | 26 => bounds26
  | 27 => bounds27
  | 28 => bounds28
  | 29 => bounds29
  | 30 => bounds30
  | 31 => bounds31
  | 32 => bounds32
  | 33 => bounds33
  | 34 => bounds34
  | 35 => bounds35
  | 36 => bounds36
  | 37 => bounds37
  | 38 => bounds38
  | 39 => bounds39
  | 40 => bounds40
  | 41 => bounds41
  | 42 => bounds42
  | 43 => bounds43
  | 44 => bounds44
  | 45 => bounds45
  | 46 => bounds46
  | 47 => bounds47
  | 48 => bounds48
  | 49 => bounds49
  | 50 => bounds50
  | 51 => bounds51
  | 52 => bounds52
  | 53 => bounds53
  | 54 => bounds54
  | 55 => bounds55
  | 56 => bounds56
  | 57 => bounds57
  | 58 => bounds58
  | 59 => bounds59
  | 60 => bounds60
  | 61 => bounds61
  | 62 => bounds62
  | 63 => bounds63
  | 64 => bounds64
  | 65 => bounds65
  | 66 => bounds66
  | 67 => bounds67
  | 68 => bounds68
  | 69 => bounds69
  | _+70 => bounds0

theorem all_bounds (z : TypeKey) (h : z.admissible) : Encloses z :=
  have e := recover z.adjacent z.weak ⟨z.common,Nat.lt_succ_of_le h.2.1⟩
    ⟨z.gone,Nat.lt_succ_of_le (h.1.trans h.2.1)⟩ h
  (show catalogue z.index = z from e) ▸ byId z.index

end T22.Price.Lanes
