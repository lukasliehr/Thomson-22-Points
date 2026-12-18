import T22.SiteJoin00
import T22.SiteJoin01
import T22.SiteJoin02
import T22.SiteJoin03
import T22.SiteJoin04
import T22.SiteJoin05
import T22.SiteJoin06
import T22.SiteJoin07
import T22.SiteJoin08
import T22.SiteJoin09
import T22.SiteJoin10
import T22.SiteJoin11
import T22.SiteJoin12
import T22.SiteJoin13
import T22.SiteJoin14
import T22.SiteJoin15

noncomputable section
namespace T22.Site
open Rank.Scalar
set_option maxHeartbeats 16000000
set_option maxRecDepth 6000
theorem all_rows : span (fun a => span (All a) 0 4) 0 4 :=
  ⟨⟨checked00, checked01, checked02, checked03, trivial⟩, ⟨checked04, checked05, checked06, checked07, trivial⟩, ⟨checked08, checked09, checked10, checked11, trivial⟩, ⟨checked12, checked13, checked14, checked15, trivial⟩, trivial⟩

theorem table {v : Kind} (hv : v.valid) {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    Valid v a b :=
  resolve a b (span.get (P := All a) (a := 0) (n := 4) (i := b) (span.get (P := fun r => span (All r) 0 4) (a := 0) (n := 4) (i := a) all_rows (Nat.zero_le _) ha)
    (Nat.zero_le _) hb) hv

end T22.Site
