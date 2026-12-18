import T22.RankCalDigits
noncomputable section
namespace T22.Price.Cal.Coeff
open T22.Price.Cal.Core
set_option maxHeartbeats 2400000

variable {a b : ℕ} (ha : a ≤ 2^36) (hb : b ≤ 2^36)
include ha hb

theorem d0 (j : J) : (digit a b 0 j : ℤ) = mon0 a b j :=
  have hp : ∀ k, 0 ≤ mon0 a b k
    | 0 => by simp only [mon0]; positivity
    | 1 => by simp only [mon0]; positivity
    | 2 => by simp only [mon0]; positivity
    | 3 => by simp only [mon0]; positivity
    | 4 => by simp only [mon0]; positivity
    | 5 => by simp only [mon0]; positivity
    | 6 => by simp only [mon0]; positivity
    | 7 => by simp only [mon0]; positivity
    | 8 => by simp only [mon0]; positivity
    | 9 => by simp only [mon0]; positivity
    | 10 => by simp only [mon0]; positivity
    | 11 => by simp only [mon0]; positivity
    | 12 => by simp only [mon0]; positivity
    | 13 => by simp only [mon0]; positivity
    | 14 => by simp only [mon0]; positivity
    | 15 => by simp only [mon0]; positivity
    | 16 => by simp only [mon0]; positivity
    | 17 => by simp only [mon0]; positivity
    | 18 => by simp only [mon0]; positivity
    | 19 => by simp only [mon0]; positivity
    | _+20 => by simp [mon0]
  unpack (i := 0) (fun x y => mon0_eval a b x y) hp ha hb (by decide) j

theorem d1 (j : J) : (digit a b 1 j : ℤ) = mon1 a b j :=
  have hp : ∀ k, 0 ≤ mon1 a b k
    | 0 => by simp only [mon1]; positivity
    | 1 => by simp only [mon1]; positivity
    | 2 => by simp only [mon1]; positivity
    | 3 => by simp only [mon1]; positivity
    | 4 => by simp only [mon1]; positivity
    | 5 => by simp only [mon1]; positivity
    | 6 => by simp only [mon1]; positivity
    | 7 => by simp only [mon1]; positivity
    | 8 => by simp only [mon1]; positivity
    | 9 => by simp only [mon1]; positivity
    | 10 => by simp only [mon1]; positivity
    | 11 => by simp only [mon1]; positivity
    | 12 => by simp only [mon1]; positivity
    | 13 => by simp only [mon1]; positivity
    | 14 => by simp only [mon1]; positivity
    | 15 => by simp only [mon1]; positivity
    | 16 => by simp only [mon1]; positivity
    | 17 => by simp only [mon1]; positivity
    | 18 => by simp only [mon1]; positivity
    | 19 => by simp only [mon1]; positivity
    | _+20 => by simp [mon1]
  unpack (i := 1) (fun x y => mon1_eval a b x y) hp ha hb (by decide) j

theorem d3 (j : J) : (digit a b 3 j : ℤ) = mon3 a b j :=
  have hp : ∀ k, 0 ≤ mon3 a b k
    | 0 => by simp only [mon3]; positivity
    | 1 => by simp only [mon3]; positivity
    | 2 => by simp only [mon3]; positivity
    | 3 => by simp only [mon3]; positivity
    | 4 => by simp only [mon3]; positivity
    | 5 => by simp only [mon3]; positivity
    | 6 => by simp only [mon3]; positivity
    | 7 => by simp only [mon3]; positivity
    | 8 => by simp only [mon3]; positivity
    | 9 => by simp only [mon3]; positivity
    | 10 => by simp only [mon3]; positivity
    | 11 => by simp only [mon3]; positivity
    | 12 => by simp only [mon3]; positivity
    | 13 => by simp only [mon3]; positivity
    | 14 => by simp only [mon3]; positivity
    | 15 => by simp only [mon3]; positivity
    | 16 => by simp only [mon3]; positivity
    | 17 => by simp only [mon3]; positivity
    | 18 => by simp only [mon3]; positivity
    | 19 => by simp only [mon3]; positivity
    | _+20 => by simp [mon3]
  unpack (i := 3) (fun x y => mon3_eval a b x y) hp ha hb (by decide) j

theorem d5 (j : J) : (digit a b 5 j : ℤ) = mon5 a b j :=
  have hp : ∀ k, 0 ≤ mon5 a b k
    | 0 => by simp only [mon5]; positivity
    | 1 => by simp only [mon5]; positivity
    | 2 => by simp only [mon5]; positivity
    | 3 => by simp only [mon5]; positivity
    | 4 => by simp only [mon5]; positivity
    | 5 => by simp only [mon5]; positivity
    | 6 => by simp only [mon5]; positivity
    | 7 => by simp only [mon5]; positivity
    | 8 => by simp only [mon5]; positivity
    | 9 => by simp only [mon5]; positivity
    | 10 => by simp only [mon5]; positivity
    | 11 => by simp only [mon5]; positivity
    | 12 => by simp only [mon5]; positivity
    | 13 => by simp only [mon5]; positivity
    | 14 => by simp only [mon5]; positivity
    | 15 => by simp only [mon5]; positivity
    | 16 => by simp only [mon5]; positivity
    | 17 => by simp only [mon5]; positivity
    | 18 => by simp only [mon5]; positivity
    | 19 => by simp only [mon5]; positivity
    | _+20 => by simp [mon5]
  unpack (i := 5) (fun x y => mon5_eval a b x y) hp ha hb (by decide) j

theorem d7 (j : J) : (digit a b 7 j : ℤ) = mon7 a b j :=
  have hp : ∀ k, 0 ≤ mon7 a b k
    | 0 => by simp only [mon7]; positivity
    | 1 => by simp only [mon7]; positivity
    | 2 => by simp only [mon7]; positivity
    | 3 => by simp only [mon7]; positivity
    | 4 => by simp only [mon7]; positivity
    | 5 => by simp only [mon7]; positivity
    | 6 => by simp only [mon7]; positivity
    | 7 => by simp only [mon7]; positivity
    | 8 => by simp only [mon7]; positivity
    | 9 => by simp only [mon7]; positivity
    | 10 => by simp only [mon7]; positivity
    | 11 => by simp only [mon7]; positivity
    | 12 => by simp only [mon7]; positivity
    | 13 => by simp only [mon7]; positivity
    | 14 => by simp only [mon7]; positivity
    | 15 => by simp only [mon7]; positivity
    | 16 => by simp only [mon7]; positivity
    | 17 => by simp only [mon7]; positivity
    | 18 => by simp only [mon7]; positivity
    | 19 => by simp only [mon7]; positivity
    | _+20 => by simp [mon7]
  unpack (i := 7) (fun x y => mon7_eval a b x y) hp ha hb (by decide) j

theorem d9 (j : J) : (digit a b 9 j : ℤ) = mon9 a b j :=
  have hp : ∀ k, 0 ≤ mon9 a b k
    | 0 => by simp only [mon9]; positivity
    | 1 => by simp only [mon9]; positivity
    | 2 => by simp only [mon9]; positivity
    | 3 => by simp only [mon9]; positivity
    | 4 => by simp only [mon9]; positivity
    | 5 => by simp only [mon9]; positivity
    | 6 => by simp only [mon9]; positivity
    | 7 => by simp only [mon9]; positivity
    | 8 => by simp only [mon9]; positivity
    | 9 => by simp only [mon9]; positivity
    | 10 => by simp only [mon9]; positivity
    | 11 => by simp only [mon9]; positivity
    | 12 => by simp only [mon9]; positivity
    | 13 => by simp only [mon9]; positivity
    | 14 => by simp only [mon9]; positivity
    | 15 => by simp only [mon9]; positivity
    | 16 => by simp only [mon9]; positivity
    | 17 => by simp only [mon9]; positivity
    | 18 => by simp only [mon9]; positivity
    | 19 => by simp only [mon9]; positivity
    | _+20 => by simp [mon9]
  unpack (i := 9) (fun x y => mon9_eval a b x y) hp ha hb (by decide) j

theorem d11 (j : J) : (digit a b 11 j : ℤ) = mon11 a b j :=
  have hp : ∀ k, 0 ≤ mon11 a b k
    | 0 => by simp only [mon11]; positivity
    | 1 => by simp only [mon11]; positivity
    | 2 => by simp only [mon11]; positivity
    | 3 => by simp only [mon11]; positivity
    | 4 => by simp only [mon11]; positivity
    | 5 => by simp only [mon11]; positivity
    | 6 => by simp only [mon11]; positivity
    | 7 => by simp only [mon11]; positivity
    | 8 => by simp only [mon11]; positivity
    | 9 => by simp only [mon11]; positivity
    | 10 => by simp only [mon11]; positivity
    | 11 => by simp only [mon11]; positivity
    | 12 => by simp only [mon11]; positivity
    | 13 => by simp only [mon11]; positivity
    | 14 => by simp only [mon11]; positivity
    | 15 => by simp only [mon11]; positivity
    | 16 => by simp only [mon11]; positivity
    | 17 => by simp only [mon11]; positivity
    | 18 => by simp only [mon11]; positivity
    | 19 => by simp only [mon11]; positivity
    | _+20 => by simp [mon11]
  unpack (i := 11) (fun x y => mon11_eval a b x y) hp ha hb (by decide) j

theorem d13 (j : J) : (digit a b 13 j : ℤ) = mon13 a b j :=
  have hp : ∀ k, 0 ≤ mon13 a b k
    | 0 => by simp only [mon13]; positivity
    | 1 => by simp only [mon13]; positivity
    | 2 => by simp only [mon13]; positivity
    | 3 => by simp only [mon13]; positivity
    | 4 => by simp only [mon13]; positivity
    | 5 => by simp only [mon13]; positivity
    | 6 => by simp only [mon13]; positivity
    | 7 => by simp only [mon13]; positivity
    | 8 => by simp only [mon13]; positivity
    | 9 => by simp only [mon13]; positivity
    | 10 => by simp only [mon13]; positivity
    | 11 => by simp only [mon13]; positivity
    | 12 => by simp only [mon13]; positivity
    | 13 => by simp only [mon13]; positivity
    | 14 => by simp only [mon13]; positivity
    | 15 => by simp only [mon13]; positivity
    | 16 => by simp only [mon13]; positivity
    | 17 => by simp only [mon13]; positivity
    | 18 => by simp only [mon13]; positivity
    | 19 => by simp only [mon13]; positivity
    | _+20 => by simp [mon13]
  unpack (i := 13) (fun x y => mon13_eval a b x y) hp ha hb (by decide) j

theorem d15 (j : J) : (digit a b 15 j : ℤ) = mon15 a b j :=
  have hp : ∀ k, 0 ≤ mon15 a b k
    | 0 => by simp only [mon15]; positivity
    | 1 => by simp only [mon15]; positivity
    | 2 => by simp only [mon15]; positivity
    | 3 => by simp only [mon15]; positivity
    | 4 => by simp only [mon15]; positivity
    | 5 => by simp only [mon15]; positivity
    | 6 => by simp only [mon15]; positivity
    | 7 => by simp only [mon15]; positivity
    | 8 => by simp only [mon15]; positivity
    | 9 => by simp only [mon15]; positivity
    | 10 => by simp only [mon15]; positivity
    | 11 => by simp only [mon15]; positivity
    | 12 => by simp only [mon15]; positivity
    | 13 => by simp only [mon15]; positivity
    | 14 => by simp only [mon15]; positivity
    | 15 => by simp only [mon15]; positivity
    | 16 => by simp only [mon15]; positivity
    | 17 => by simp only [mon15]; positivity
    | 18 => by simp only [mon15]; positivity
    | 19 => by simp only [mon15]; positivity
    | _+20 => by simp [mon15]
  unpack (i := 15) (fun x y => mon15_eval a b x y) hp ha hb (by decide) j

theorem d17 (j : J) : (digit a b 17 j : ℤ) = mon17 a b j :=
  have hp : ∀ k, 0 ≤ mon17 a b k
    | 0 => by simp only [mon17]; positivity
    | 1 => by simp only [mon17]; positivity
    | 2 => by simp only [mon17]; positivity
    | 3 => by simp only [mon17]; positivity
    | 4 => by simp only [mon17]; positivity
    | 5 => by simp only [mon17]; positivity
    | 6 => by simp only [mon17]; positivity
    | 7 => by simp only [mon17]; positivity
    | 8 => by simp only [mon17]; positivity
    | 9 => by simp only [mon17]; positivity
    | 10 => by simp only [mon17]; positivity
    | 11 => by simp only [mon17]; positivity
    | 12 => by simp only [mon17]; positivity
    | 13 => by simp only [mon17]; positivity
    | 14 => by simp only [mon17]; positivity
    | 15 => by simp only [mon17]; positivity
    | 16 => by simp only [mon17]; positivity
    | 17 => by simp only [mon17]; positivity
    | 18 => by simp only [mon17]; positivity
    | 19 => by simp only [mon17]; positivity
    | _+20 => by simp [mon17]
  unpack (i := 17) (fun x y => mon17_eval a b x y) hp ha hb (by decide) j

theorem d19 (j : J) : (digit a b 19 j : ℤ) = mon19 a b j :=
  have hp : ∀ k, 0 ≤ mon19 a b k
    | 0 => by simp only [mon19]; positivity
    | 1 => by simp only [mon19]; positivity
    | 2 => by simp only [mon19]; positivity
    | 3 => by simp only [mon19]; positivity
    | 4 => by simp only [mon19]; positivity
    | 5 => by simp only [mon19]; positivity
    | 6 => by simp only [mon19]; positivity
    | 7 => by simp only [mon19]; positivity
    | 8 => by simp only [mon19]; positivity
    | 9 => by simp only [mon19]; positivity
    | 10 => by simp only [mon19]; positivity
    | 11 => by simp only [mon19]; positivity
    | 12 => by simp only [mon19]; positivity
    | 13 => by simp only [mon19]; positivity
    | 14 => by simp only [mon19]; positivity
    | 15 => by simp only [mon19]; positivity
    | 16 => by simp only [mon19]; positivity
    | 17 => by simp only [mon19]; positivity
    | 18 => by simp only [mon19]; positivity
    | 19 => by simp only [mon19]; positivity
    | _+20 => by simp [mon19]
  unpack (i := 19) (fun x y => mon19_eval a b x y) hp ha hb (by decide) j

end T22.Price.Cal.Coeff
