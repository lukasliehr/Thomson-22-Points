import T22.RefRows
import T22.RefContraction

noncomputable section
namespace T22.Labelled.Fast
open Factory T22.Labelled.Kronecker MvPolynomial Finset Entry

def selector (i : Label) (k : Fin 6) (j : Label) := lookup featureLink i j k.val

set_option maxHeartbeats 4000000 in
theorem selector_bound : ∀ i k j, selector i k j < 378 := by decide +kernel

def vectorAt (i : Label) (k : Fin 6) (j : Label) (d : ℕ) :=
  let v := selector i k j
  fetch (chunks.getD (v/18) []) (v%18) d

theorem good_row (i : Label) (k : Fin 6) (j : Label) {d : ℕ} (hd : d < 6) :
    Good (yWord i k j) d (vectorAt i k j d) :=
  let v := selector i k j
  have hv : v < 378 := selector_bound i k j
  let t : Fin 21 := ⟨v/18,by omega⟩
  have checked := CAP.Wsos.allN_iff _ _ |>.mp (checkedChunk t) (v%18) (Nat.mod_lt v (by decide))
  have cells := good ((CAP.Wsos.allN_iff _ _).mp checked d hd)
  have e : v%18 + 18*t.val = v := Nat.mod_add_div _ _
  by simpa only [e] using! cells

def gramTerm (i j h : Label) (k : Fin 6) (d e : ℕ) : ℤ :=
  dot (vectorAt i k j d) (vectorAt i k h e)

def partialCross (i j h : Label) (k : Fin 6) (x y : Entry) : Entry :=
  total (fun d => total (fun e =>
    ((rat (gramTerm i j h k d e) (4^34)).times (x.power d)).times (y.power e))
      (6-k.val)) (6-k.val)

theorem partialCross_eq {i j h : Label} (k : Fin 6) {x v : Entry} {U V : Poly}
    (hij : i ≠ j) (hih : i ≠ h) (hx : Coord triples i j x U) (hv : Coord triples i h v V) :
    Models triples (partialCross i j h k x v)
      (∑ r : Fin 106, plug ((factor rootFeatures i k).feature j r) U *
        plug ((factor rootFeatures i k).feature h r) V) :=
  let u := plug (normCoord (band i j).segment.prod) U
  let w := plug (normCoord (band i h).segment.prod) V
  let A := fun r : Fin 106 => fun d => C ((y i k j r d : ℝ)/2^34)*u^d
  let B := fun r : Fin 106 => fun e => C ((y i k h r e : ℝ)/2^34)*w^e
  let T := fun d e => ∑ r : Fin 106, A r d * B r e
  let n := 6-k.val
  have hp : Models triples (partialCross i j h k x v)
      (∑ d ∈ range n, ∑ e ∈ range n, T d e) :=
    Models.total (q := fun d => ∑ e ∈ range n, T d e) n fun d hd =>
      Models.total (q := T d) n fun e he =>
        ((((Models.rat (gramTerm i j h k d e) (4^34) (by norm_num)).times
          ((hx hij).power d)).times ((hv hih).power e)).congr
            ((show C ((gramTerm i j h k d e : ℝ) / (↑(4^34 : ℕ) : ℝ)) * u^d * w^e =
               C ((gramTerm i j h k d e : ℝ) / 4^34) * u^d * w^e by simp only [Nat.cast_pow,Nat.cast_ofNat]).trans
              (num_eq k d e (good_row i k j (by omega)) (good_row i k h (by omega)) (u^d) (w^e)).symm))
  hp.congr ((product_sum n A B).symm.trans
    (sum_congr rfl fun a _ => congrArg₂ (· * ·)
      (feature_poly hij k a U).symm (feature_poly hih k a V).symm))

def packedRoot (i j h : Label) (u v w x y : Entry) : Entry :=
  sumF fun k : Fin 6 => (partialCross i j h k x y).times (arc u v w k.val)

theorem packedRoot_eq {i j h : Label} {u v w x y : Entry} {U V W : Poly}
    (hij : i ≠ j) (hih : i ≠ h)
    (hu : Models triples u U) (hv : Models triples v V) (hw : Models triples w W)
    (hx : Coord triples i j x U) (hy : Coord triples i h y V) :
    Models triples (packedRoot i j h u v w x y) ((forms candidate).data.rootPoly i j h U V W) :=
  (Models.sumF fun k : Fin 6 =>
    (partialCross_eq k hij hih hx hy).times (arc_eq hu hv hw k.val)).congr
      (by unfold Data.rootPoly forms candidate data factor
          simp [Matrix.one_apply])

end T22.Labelled.Fast
