import T22.MomentScreenData
import T22.MomentScreenPack

namespace T22.Split.Filter18
open CAP.Enum
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem atBlock {b n k : ℕ}
    (hc : allBelow (fun j => verify (b+j)) n = true) (h₁ : b ≤ k) (h₂ : k < b+n) :
    verify k = true :=
  by simpa only [Nat.add_sub_of_le h₁] using (allBelow_iff _ _).mp hc (k-b) (by omega)

private theorem block0 : allBelow (fun j => verify (0+j)) 128 = true := by decide +kernel

private theorem block1 : allBelow (fun j => verify (128+j)) 128 = true := by decide +kernel

private theorem block2 : allBelow (fun j => verify (256+j)) 128 = true := by decide +kernel

private theorem block3 : allBelow (fun j => verify (384+j)) 128 = true := by decide +kernel

private theorem block4 : allBelow (fun j => verify (512+j)) 128 = true := by decide +kernel

private theorem block5 : allBelow (fun j => verify (640+j)) 128 = true := by decide +kernel

private theorem block6 : allBelow (fun j => verify (768+j)) 128 = true := by decide +kernel

private theorem block7 : allBelow (fun j => verify (896+j)) 128 = true := by decide +kernel

private theorem block8 : allBelow (fun j => verify (1024+j)) 128 = true := by decide +kernel

private theorem block9 : allBelow (fun j => verify (1152+j)) 128 = true := by decide +kernel

private theorem block10 : allBelow (fun j => verify (1280+j)) 128 = true := by decide +kernel

private theorem block11 : allBelow (fun j => verify (1408+j)) 128 = true := by decide +kernel

private theorem block12 : allBelow (fun j => verify (1536+j)) 128 = true := by decide +kernel

private theorem block13 : allBelow (fun j => verify (1664+j)) 128 = true := by decide +kernel

private theorem block14 : allBelow (fun j => verify (1792+j)) 128 = true := by decide +kernel

private theorem block15 : allBelow (fun j => verify (1920+j)) 128 = true := by decide +kernel

private theorem block16 : allBelow (fun j => verify (2048+j)) 128 = true := by decide +kernel

private theorem block17 : allBelow (fun j => verify (2176+j)) 128 = true := by decide +kernel

private theorem block18 : allBelow (fun j => verify (2304+j)) 128 = true := by decide +kernel

private theorem block19 : allBelow (fun j => verify (2432+j)) 128 = true := by decide +kernel

private theorem block20 : allBelow (fun j => verify (2560+j)) 128 = true := by decide +kernel

private theorem block21 : allBelow (fun j => verify (2688+j)) 128 = true := by decide +kernel

private theorem block22 : allBelow (fun j => verify (2816+j)) 128 = true := by decide +kernel

private theorem block23 : allBelow (fun j => verify (2944+j)) 128 = true := by decide +kernel

private theorem block24 : allBelow (fun j => verify (3072+j)) 50 = true := by decide +kernel

theorem verified {k : ℕ} (hk : k < 3122) : verify k = true := by
  have i : k/128 < 25 := by omega
  interval_cases h : k/128
  · exact atBlock (b:=0) block0 (by omega) (by omega)
  · exact atBlock (b:=128) block1 (by omega) (by omega)
  · exact atBlock (b:=256) block2 (by omega) (by omega)
  · exact atBlock (b:=384) block3 (by omega) (by omega)
  · exact atBlock (b:=512) block4 (by omega) (by omega)
  · exact atBlock (b:=640) block5 (by omega) (by omega)
  · exact atBlock (b:=768) block6 (by omega) (by omega)
  · exact atBlock (b:=896) block7 (by omega) (by omega)
  · exact atBlock (b:=1024) block8 (by omega) (by omega)
  · exact atBlock (b:=1152) block9 (by omega) (by omega)
  · exact atBlock (b:=1280) block10 (by omega) (by omega)
  · exact atBlock (b:=1408) block11 (by omega) (by omega)
  · exact atBlock (b:=1536) block12 (by omega) (by omega)
  · exact atBlock (b:=1664) block13 (by omega) (by omega)
  · exact atBlock (b:=1792) block14 (by omega) (by omega)
  · exact atBlock (b:=1920) block15 (by omega) (by omega)
  · exact atBlock (b:=2048) block16 (by omega) (by omega)
  · exact atBlock (b:=2176) block17 (by omega) (by omega)
  · exact atBlock (b:=2304) block18 (by omega) (by omega)
  · exact atBlock (b:=2432) block19 (by omega) (by omega)
  · exact atBlock (b:=2560) block20 (by omega) (by omega)
  · exact atBlock (b:=2688) block21 (by omega) (by omega)
  · exact atBlock (b:=2816) block22 (by omega) (by omega)
  · exact atBlock (b:=2944) block23 (by omega) (by omega)
  · exact atBlock (b:=3072) block24 (by omega) (by omega)

theorem count_verified : listSum rowCount 3122 = 48417 := by decide +kernel

end T22.Split.Filter18
