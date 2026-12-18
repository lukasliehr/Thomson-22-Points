import T22.Streams
import T22.Endgame
import T22.Transport
import T22.FaceNarrow

/-! The reference row and the nine final graph6 records. -/
namespace T22.Census
open Rank.Labels Endgame
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def refCode : ℕ := 0x3d98e28584c2208c10c106081820204070401820060800e1000710001f8
def relabel : Vertex → Vertex := ![0, 15, 2, 21, 18, 3, 13, 11, 19, 12, 8, 9, 1, 6, 20, 4, 17, 7, 10, 5, 16, 14]
def inverse : Vertex → Vertex := ![0, 12, 2, 5, 15, 19, 13, 17, 10, 11, 18, 7, 9, 6, 21, 1, 20, 16, 4, 8, 14, 3]

def refPerm : Equiv.Perm Vertex where
  toFun := relabel
  invFun := inverse
  left_inv := show ∀ i, inverse (relabel i) = i from by decide +kernel
  right_inv := show ∀ i, relabel (inverse i) = i from by decide +kernel

theorem refRecord : split.row 63626 = refCode := by decide +kernel

theorem refGraph : ∀ i j, edge refCode (refPerm i) (refPerm j) = Face.edge i j :=
  by decide +kernel

def index : Row → ℕ
  | .r262 => 262
  | .r264 => 264
  | .r454 => 454
  | .r455 => 455
  | .r5997 => 5997
  | .r10154 => 10154
  | .r12272 => 12272
  | .r12279 => 12279
  | .r12280 => 12280

def graph : Row → ℕ
  | .r262 => 0x3d9ca2c484c2208c10c106081020704020403820061800c1000e10003b8
  | .r264 => 0x3d98e28584c2208c10c106081820304030401820060800e1000710001f8
  | .r454 => 0x3d9ca2858482608c10810e08102060407040182007080043000f10001d8
  | .r455 => 0x3d98e28505c2208c10c10408382020c060403820060800e1000530001e8
  | .r5997 => 0x3d98e2850582608c10c10408382020c0604030200e0800c3000d10001d8
  | .r10154 => 0x3d9ca2c48482608831810c0830204040e04030200a0800e1000710001f8
  | .r12272 => 0x3d98e28584c2308410c106081820304020403820060800e1000710001f8
  | .r12279 => 0x3d98e28584c2308410c106081820304030401820060800e1000710001f8
  | .r12280 => 0x3d98e2858482608c10810c0830206040704010200e0800c3000e50003c8

abbrev Link (r : Row) := index r < weak.size ∧ weak.row (index r) = graph r ∧
  r.mesh.edges.length = 60 ∧ r.mesh.edges.Nodup ∧
  ∀ i j, edge (graph r) i j = (r.mesh.edges.contains (i,j) || r.mesh.edges.contains (j,i))

theorem finalRecord : ∀ r, Link r
  | .r262 => by decide +kernel
  | .r264 => by decide +kernel
  | .r454 => by decide +kernel
  | .r455 => by decide +kernel
  | .r5997 => by decide +kernel
  | .r10154 => by decide +kernel
  | .r12272 => by decide +kernel
  | .r12279 => by decide +kernel
  | .r12280 => by decide +kernel

theorem matches_row (r : Row) (i j : Vertex) :
    edge (graph r) i j = true ↔ r.mesh.adj i j := by
  simp [Mesh.adj,(finalRecord r).2.2.2.2 i j]

end T22.Census
