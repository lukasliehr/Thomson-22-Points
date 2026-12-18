import T22.RankCensusCuts

/-! A checked upper degree may be supplied by the caller, or
verified at the same time as the mandatory lower degree. -/
noncomputable section
namespace T22.Split.SevenPrice
open CAP CAP.Enum T22.Rank T22.Rank.Labels Layers Lanes

def test (q : Graph) :=
  use (bytes (matrix q)) fun z => use (grid z) fun p => use (compute p) enough

def quick (q : Graph) := Lanes.floor q && test q
def limited (q : Graph) :=
  allBelow (fun i => let d := population (slot 22 (matrix q) i)
                     Nat.ble 4 d && Nat.blt d 8) 22
def checked (q : Graph) := limited q && test q

theorem clash {q : Graph} (h : layout q = true) (hs : test q = true)
    (lo : ∀ i, 4 ≤ degree q i) (hi : ∀ i, degree q i ≤ 7) : Endpoints q := by
  intro hq
  have hu : enough (compute (plane (code q))) = true := by
    simpa only [test, use_eq, Lanes.matrix_eq h lo] using! hs
  have low := (enough_ok hu).trans_le (bound hi)
  have high : -14304781 + Rank.pairs (Scalar.entry q) ≤ 0 :=
    (Scalar.net_eq q).symm.trans_le hq.sign
  exact False.elim (by omega)

theorem quick_ok {q : Graph} (h : layout q = true) (test : quick q = true) : ExactEndpoint 7 q :=
  let ⟨hl,ht⟩ := Bool.and_eq_true_iff.mp test
  clash h ht (fun i => (Nat.ble_eq.mp ((allBelow_iff _ _).mp hl i.val i.isLt)).trans_eq
    (Terminal.valence h i))

theorem checked_ok {q : Graph} (h : layout q = true) (test : checked q = true) :
    ExactEndpoint 8 q :=
  let ⟨hl,ht⟩ := Bool.and_eq_true_iff.mp test
  have both (i : Vertex) : 4 ≤ degree q i ∧ degree q i ≤ 7 :=
    let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp hl i.val i.isLt)
    ⟨(Nat.ble_eq.mp h1).trans_eq (Terminal.valence h i),
      (Terminal.valence h i).symm.trans_le (Nat.le_of_lt_succ (Nat.blt_eq.mp h2))⟩
  fun _ => clash h ht (fun i => (both i).1) (fun i => (both i).2)

theorem batch {a : Flat} {lo hi : ℕ}
    (h : allBelow (fun j => use (a.row (Nat.add lo j)) checked) (hi-lo) = true) :
    Rejected a lo hi :=
  fun j jl ju => checked_ok (decorated_layout _) (by
    simpa only [use_eq,Nat.add_eq,Nat.add_sub_of_le jl] using
      (allBelow_iff _ _).mp h (j-lo) (by omega))

#print axioms batch
end T22.Split.SevenPrice
