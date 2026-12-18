import T22.MomentScreenRoutes

namespace T22.Split.Filter18
open CAP.Enum
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000
set_option Elab.async false

private theorem atBand {b n k : ℕ}
    (hc : allBelow (fun j => route (b+j)) n = true) (h₁ : b ≤ k) (h₂ : k < b+n) :
    route k = true :=
  by simpa only [Nat.add_sub_of_le h₁] using (allBelow_iff _ _).mp hc (k-b) (by omega)

private theorem strip0: allBelow (fun j => route (0+j)) 256 = true := by decide +kernel

private theorem strip256: allBelow (fun j => route (256+j)) 256 = true := by decide +kernel

private theorem strip512: allBelow (fun j => route (512+j)) 256 = true := by decide +kernel

private theorem strip768: allBelow (fun j => route (768+j)) 256 = true := by decide +kernel

private theorem strip1024: allBelow (fun j => route (1024+j)) 256 = true := by decide +kernel

private theorem strip1280: allBelow (fun j => route (1280+j)) 256 = true := by decide +kernel

private theorem strip1536: allBelow (fun j => route (1536+j)) 256 = true := by decide +kernel

private theorem strip1792: allBelow (fun j => route (1792+j)) 256 = true := by decide +kernel

private theorem strip2048: allBelow (fun j => route (2048+j)) 256 = true := by decide +kernel

private theorem strip2304: allBelow (fun j => route (2304+j)) 256 = true := by decide +kernel

private theorem strip2560: allBelow (fun j => route (2560+j)) 256 = true := by decide +kernel

private theorem strip2816: allBelow (fun j => route (2816+j)) 256 = true := by decide +kernel

private theorem strip3072: allBelow (fun j => route (3072+j)) 50 = true := by decide +kernel

theorem routed_all {k : ℕ} (hk : k < 3122) : route k = true := by
  have i : k/256 < 13 := by omega
  interval_cases h : k/256
  · exact atBand (b:=0) strip0 (by omega) (by omega)
  · exact atBand (b:=256) strip256 (by omega) (by omega)
  · exact atBand (b:=512) strip512 (by omega) (by omega)
  · exact atBand (b:=768) strip768 (by omega) (by omega)
  · exact atBand (b:=1024) strip1024 (by omega) (by omega)
  · exact atBand (b:=1280) strip1280 (by omega) (by omega)
  · exact atBand (b:=1536) strip1536 (by omega) (by omega)
  · exact atBand (b:=1792) strip1792 (by omega) (by omega)
  · exact atBand (b:=2048) strip2048 (by omega) (by omega)
  · exact atBand (b:=2304) strip2304 (by omega) (by omega)
  · exact atBand (b:=2560) strip2560 (by omega) (by omega)
  · exact atBand (b:=2816) strip2816 (by omega) (by omega)
  · exact atBand (b:=3072) strip3072 (by omega) (by omega)

end T22.Split.Filter18
