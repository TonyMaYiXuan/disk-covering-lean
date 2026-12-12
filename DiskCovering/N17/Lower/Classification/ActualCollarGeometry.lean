module

public import DiskCovering.N17.Lower.Classification.ActualCollarChains
meta import DiskCovering.N17.Lower.Classification.ActualCollarChains
public import DiskCovering.N17.Lower.Classification.ActualFanResources
meta import DiskCovering.N17.Lower.Classification.ActualFanResources

@[expose] public section

/-! Geometric interpretation of the checked collar chains.

Only actual unit anchors and radius rods occur in `Realization`. In
particular its fields do not assume a winding number, route inequality,
price, convexity of the inner polygon, or symmetry of the competitor.
The turn at index j is the start of owner j's responsibility interval;
the original anchor j is its end.
-/

namespace DiskCovering.N17.Lower.Classification.CollarChains
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

open DiskCovering.N17.Lower.Classification.DirectCertificate DiskCovering.N17.Lower.Classification.ActualScalar DiskCovering.N17.Lower.Classification.ActualPrice ActualPriceInput.ActualPrice
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.AngleIncrement
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Radial.BoundaryArcCapacity
open scoped BigOperators

noncomputable section

structure Realization (w : Word) (ρ : ℝ) where
  node : ℕ → Point
  turn : ℕ → ℝ
  facePoint : Face → Point
  outer_count : w.outer = 11 ∨ w.outer = 12 ∨ w.outer = 13
  inner_count : w.inner = 17 - w.outer
  radius_nonneg : 0 ≤ ρ
  radius_upper : ρ < structuralUpper
  anchor : ∀ j < w.outer, node j = boundaryPoint (turn (j + 1))
  period : turn w.outer = turn 0 + 1
  ordered : ∀ i j, i ≤ j → j ≤ w.outer → turn i ≤ turn j
  arc_upper : ∀ j < w.outer, turn (j + 1) - turn j ≤ arcTurnCap
  boundary_left : ∀ j < w.outer,
    length (vsub (node j) (node (w.ownerNode j))) ≤ ρ
  boundary_right : ∀ j < w.outer,
    length (vsub (node j) (node (w.ownerNode ((j + 1) % w.outer)))) ≤ ρ
  face_rod : ∀ f ∈ w.mixedFaces, ∀ v ∈ faceVertices f,
    length (vsub (facePoint f) (node (w.outer + v))) ≤ ρ

theorem sqDist_le_of_length {x y : Point} {r : ℝ} (hr : 0 ≤ r)
    (h : length (vsub x y) ≤ r) : sqDist x y ≤ r^2 := by
  have hn := length_nonneg (vsub x y)
  have hs := length_sq (vsub x y)
  change length (vsub x y)^2 = sqDist x y at hs
  nlinarith

theorem sqDist_comm (x y : Point) : sqDist x y = sqDist y x := by
  dsimp [sqDist]
  ring

theorem mod_add_one (a n : ℕ) : (a % n + 1) % n = (a + 1) % n := by
  simp only [Nat.add_mod, Nat.mod_mod]

theorem pred_mod_next (a n : ℕ) (ha : 0 < a) : ((a - 1) % n + 1) % n = a % n := by
  rw [mod_add_one, Nat.sub_add_cancel ha]

theorem previous_mod (j n : ℕ) (hn : 0 < n) (hj : j < n) :
    (j + n - 1) % n = if j = 0 then n - 1 else j - 1 := by
  by_cases hz : j = 0
  · subst j
    simp [Nat.mod_eq_of_lt (show n - 1 < n by omega)]
  · have he : j + n - 1 = (j - 1) + n := by omega
    rw [he, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt (show j - 1 < n by omega), ite_eq_right hz]

theorem previous_next (j n : ℕ) (hn : 0 < n) (hj : j < n) :
    (((j + n - 1) % n) + 1) % n = j := by
  rw [previous_mod j n hn hj]
  by_cases hz : j = 0
  · subst j
    rw [ite_eq_left rfl, Nat.sub_add_cancel hn, Nat.mod_self]
  · rw [ite_eq_right hz, Nat.sub_add_cancel (show 1 ≤ j by omega), Nat.mod_eq_of_lt hj]

theorem oriented_common_disk (node : ℕ → Point) {a b : ℕ} {c : Point} {r : ℝ}
    (hc : r^2 < sqNorm c) (ha : sqDist (node a) c ≤ r^2)
    (hb : sqDist (node b) c ≤ r^2) :
    orientedValue (fun e => signedIncrement (node e.1) (node e.2)) (a, b) =
      signedIncrement (node a) (node b) := by
  by_cases hab : a < b
  · simp [orientedValue, hab]
  · by_cases hba : b < a
    · simp only [orientedValue, hab, hba, ite_false, ite_true]
      rw [signedIncrement_common_disk hc hb ha, signedIncrement_common_disk hc ha hb]
      ring
    · have he : a = b := by omega
      subst b
      rw [signedIncrement_common_disk hc ha ha]
      simp [orientedValue]

theorem canonical_triangle_zero (node : ℕ → Point) (a b c : ℕ) {z : Point} {r : ℝ}
    (hz : r^2 < sqNorm z) (ha : sqDist (node a) z ≤ r^2)
    (hb : sqDist (node b) z ≤ r^2) (hc : sqDist (node c) z ≤ r^2) :
    value (fun e => signedIncrement (node e.1) (node e.2))
      [(a, b), (b, c), (c, a)] = 0 := by
  simp only [value, sumOn_cons, sumOn_nil, add_zero]
  rw [oriented_common_disk node hz ha hb, oriented_common_disk node hz hb hc,
    oriented_common_disk node hz hc ha]
  linarith [triangle_signedIncrement_zero hz ha hb hc]

namespace Realization
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

variable {w : Word} {ρ : ℝ} (X : Realization w ρ)

def arc (j : ℕ) : ℝ := X.turn (j + 1) - X.turn j
def edge (e : Edge) : ℝ := signedIncrement (X.node e.1) (X.node e.2)
def core (i : ℕ) : Point := X.node (w.coreNode i)
def owner (j : ℕ) : Point := X.node (w.ownerNode j)
def delta (i : ℕ) : ℝ := signedIncrement (X.core i) (X.core ((i + 1) % w.inner)) /
  (2 * Real.pi)

include X in
theorem outer_pos : 0 < w.outer := by rcases X.outer_count with h | h | h <;> omega
include X in
theorem inner_pos : 0 < w.inner := by
  have hi := X.inner_count
  rcases X.outer_count with h | h | h <;> omega

include X in
theorem small : 3 * ρ < 1 := by
  have hu := X.radius_upper.trans structuralUpper_lt_third
  linarith

theorem arc_nonneg {j : ℕ} (hj : j < w.outer) : 0 ≤ X.arc j :=
  sub_nonneg.mpr (X.ordered j (j + 1) (by omega) (by omega))

theorem arc_sum : sumOn (List.range w.outer) X.arc = 1 := by
  change sumOn (List.range w.outer) (fun j => X.turn (j + 1) - X.turn j) = 1
  have hsum (n : ℕ) : sumOn (List.range n) (fun j => X.turn (j + 1) - X.turn j) = X.turn n - X.turn 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, sumOn_append, ih]
        simp only [sumOn_cons, sumOn_nil, add_zero]
        ring
  rw [hsum, X.period]
  ring

theorem anchor_unit {j : ℕ} (hj : j < w.outer) : sqNorm (X.node j) = 1 := by
  rw [X.anchor j hj]
  exact boundaryPoint_sqNorm _

theorem owner_far {j : ℕ} (hj : j < w.outer) : ρ^2 < sqNorm (X.owner j) :=
  boundary_owner_far_from_origin (X.anchor_unit hj) X.radius_nonneg
    (by linarith [X.small, X.radius_nonneg]) (X.boundary_left j hj)

theorem owner_large_ball {j : ℕ} (hj : j < w.outer) :
    (2 * ρ)^2 < sqNorm (X.owner j) := by
  have hq : length (X.node j) = 1 := by
    have hs := length_sq (X.node j)
    rw [X.anchor_unit hj] at hs
    nlinarith [length_nonneg (X.node j)]
  have ht := length_vsub_triangle (X.node j) (X.owner j) (0, 0)
  have ht' : length (X.node j) ≤ length (vsub (X.node j) (X.owner j)) +
      length (X.owner j) := by simpa [vsub] using ht
  have hrod := X.boundary_left j hj
  change length (vsub (X.node j) (X.owner j)) ≤ ρ at hrod
  have hl := length_nonneg (X.owner j)
  have hs := length_sq (X.owner j)
  nlinarith [X.small, X.radius_nonneg]

theorem triangle_zero (t : Triangle) (ht : t.check w = true) : value X.edge (t.edges w) = 0 := by
  cases t with
  | face a b c =>
      have hh : a < 17 ∧ b < 17 ∧ c < 17 ∧
          (a < w.outer ∨ b < w.outer ∨ c < w.outer) ∧
          sortedFace a b c ∈ w.mixedFaces ∧
          ∀ v ∈ [a, b, c], v ∈ faceVertices (sortedFace a b c) := of_decide_eq_true ht
      let z := X.facePoint (sortedFace a b c)
      have hrod (v : ℕ) (hv : v ∈ [a, b, c]) :
          length (vsub z (X.node (w.outer + v))) ≤ ρ :=
        X.face_rod _ hh.2.2.2.2.1 v (hh.2.2.2.2.2 v hv)
      have hfar : ρ^2 < sqNorm z := by
        rcases hh.2.2.2.1 with ha | hb | hc
        · exact boundary_supported_witness_far (X.anchor_unit ha) X.radius_nonneg X.small
            (X.boundary_left a ha) (hrod a (by simp))
        · exact boundary_supported_witness_far (X.anchor_unit hb) X.radius_nonneg X.small
            (X.boundary_left b hb) (hrod b (by simp))
        · exact boundary_supported_witness_far (X.anchor_unit hc) X.radius_nonneg X.small
            (X.boundary_left c hc) (hrod c (by simp))
      apply canonical_triangle_zero X.node (w.outer + a) (w.outer + b) (w.outer + c) hfar
      all_goals
        rw [sqDist_comm]
        apply sqDist_le_of_length X.radius_nonneg
        apply hrod
        simp
  | anchor j =>
      have hj : j < w.outer := of_decide_eq_true ht
      have hjn : (j + 1) % w.outer < w.outer := Nat.mod_lt _ X.outer_pos
      have hfar : ρ^2 < sqNorm (X.node j) := by
        rw [X.anchor_unit hj]
        nlinarith [X.small, X.radius_nonneg]
      apply canonical_triangle_zero X.node (w.ownerNode j)
        (w.ownerNode ((j + 1) % w.outer)) j hfar
      · rw [sqDist_comm]
        exact sqDist_le_of_length X.radius_nonneg (X.boundary_left j hj)
      · rw [sqDist_comm]
        exact sqDist_le_of_length X.radius_nonneg (X.boundary_right j hj)
      · simpa [sqDist, owner] using sq_nonneg ρ
  | owner j =>
      have hj : j < w.outer := of_decide_eq_true ht
      have hp : (j + w.outer - 1) % w.outer < w.outer := Nat.mod_lt _ X.outer_pos
      have hn := previous_next j w.outer X.outer_pos hj
      have hleft := X.boundary_right ((j + w.outer - 1) % w.outer) hp
      rw [hn] at hleft
      apply canonical_triangle_zero X.node ((j + w.outer - 1) % w.outer)
        (w.ownerNode j) j (X.owner_far hj)
      · exact sqDist_le_of_length X.radius_nonneg hleft
      · simpa [sqDist, owner] using sq_nonneg ρ
      · exact sqDist_le_of_length X.radius_nonneg (X.boundary_left j hj)

theorem chain_identity {ts : List Triangle} {source target : List Edge}
    (hc : identityCheck w ts source target = true) : value X.edge source = value X.edge target :=
  identityCheck_sound hc X.edge X.triangle_zero

def biiPoint (i : ℕ) : Point :=
  X.facePoint (sortedFace (w.outer + i) (w.outer + (i + 1) % w.inner) (w.guard i))

theorem bii_checked (hw : w.windingCheck = true) {i : ℕ} (hi : i < w.inner) :
    (w.bii i).check w = true := by
  have hall := (Bool.and_eq_true_iff.mp hw).1
  have hbase : w.bii i ∈ (List.range w.inner).map w.bii :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hm : w.bii i ∈ w.windingTriangles := by
    simp only [DiskCovering.N17.Lower.Classification.CollarChains.Word.windingTriangles, DiskCovering.N17.Lower.Classification.CollarChains.Word.mixedTriangles, List.mem_append]
    tauto
  exact List.all_eq_true.mp hall (w.bii i) hm

theorem bii_rods (hw : w.windingCheck = true) {i : ℕ} (hi : i < w.inner) :
    w.guard i < w.outer ∧
      length (vsub (X.biiPoint i) (X.core i)) ≤ ρ ∧
      length (vsub (X.biiPoint i) (X.core ((i + 1) % w.inner))) ≤ ρ ∧
      length (vsub (X.biiPoint i) (X.owner (w.guard i))) ≤ ρ := by
  have ht := bii_checked hw hi
  have hh : w.outer + i < 17 ∧ w.outer + (i + 1) % w.inner < 17 ∧ w.guard i < 17 ∧
      (w.outer + i < w.outer ∨ w.outer + (i + 1) % w.inner < w.outer ∨ w.guard i < w.outer) ∧
      sortedFace (w.outer + i) (w.outer + (i + 1) % w.inner) (w.guard i) ∈ w.mixedFaces ∧
      ∀ v ∈ [w.outer + i, w.outer + (i + 1) % w.inner, w.guard i],
        v ∈ faceVertices (sortedFace (w.outer + i) (w.outer + (i + 1) % w.inner) (w.guard i)) :=
    of_decide_eq_true ht
  have hrod (v : ℕ) (hv : v ∈ [w.outer + i, w.outer + (i + 1) % w.inner, w.guard i]) :
      length (vsub (X.biiPoint i) (X.node (w.outer + v))) ≤ ρ :=
    X.face_rod _ hh.2.2.2.2.1 v (hh.2.2.2.2.2 v hv)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · simpa [core, DiskCovering.N17.Lower.Classification.CollarChains.Word.coreNode, two_mul, Nat.add_assoc] using hrod (w.outer + i) (by simp)
  · simpa [core, DiskCovering.N17.Lower.Classification.CollarChains.Word.coreNode, two_mul, Nat.add_assoc] using
      hrod (w.outer + (i + 1) % w.inner) (by simp)
  · exact hrod (w.guard i) (by simp)

theorem bii_far (hw : w.windingCheck = true) {i : ℕ} (hi : i < w.inner) :
    ρ^2 < sqNorm (X.biiPoint i) := by
  have h := X.bii_rods hw hi
  exact boundary_supported_witness_far (X.anchor_unit h.1) X.radius_nonneg X.small
    (X.boundary_left _ h.1) h.2.2.2

theorem core_edge (hw : w.windingCheck = true) {i : ℕ} (hi : i < w.inner) :
    orientedValue X.edge (w.coreNode i, w.coreNode ((i + 1) % w.inner)) =
      2 * Real.pi * X.delta i := by
  have h := X.bii_rods hw hi
  have hs (x : Point) (hx : length (vsub (X.biiPoint i) x) ≤ ρ) :
      sqDist x (X.biiPoint i) ≤ ρ^2 := by
    rw [sqDist_comm]
    exact sqDist_le_of_length X.radius_nonneg hx
  change orientedValue (fun e => signedIncrement (X.node e.1) (X.node e.2))
    (w.coreNode i, w.coreNode ((i + 1) % w.inner)) = _
  rw [oriented_common_disk X.node (X.bii_far hw hi) (hs _ h.2.1) (hs _ h.2.2.1)]
  dsimp [delta, core]
  field_simp [ne_of_gt Real.pi_pos]

theorem core_path (hw : w.windingCheck = true) (i len : ℕ) :
    value X.edge (w.corePath i len) =
      2 * Real.pi * sumOn (List.range len) (fun h => X.delta ((i + h) % w.inner)) := by
  unfold DiskCovering.N17.Lower.Classification.CollarChains.Word.corePath value
  rw [sumOn_map, ← sumOn_mul]
  apply sumOn_congr
  intro h _
  have he := mod_add_one (i + h) w.inner
  simpa only [he] using X.core_edge hw (Nat.mod_lt _ X.inner_pos : (i + h) % w.inner < w.inner)

theorem circle_increment_nonneg (a d : ℝ) (hd : 0 ≤ d) (hsmall : d < Real.pi) :
    signedIncrement (circlePoint a) (circlePoint (a + d)) = d := by
  unfold signedIncrement
  rw [pointComplex_circlePoint_ratio]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hsmall.le⟩

theorem boundary_increment_nonneg (a d : ℝ) (hd : 0 ≤ d) (hsmall : d < 1 / 2) :
    signedIncrement (boundaryPoint a) (boundaryPoint (a + d)) = 2 * Real.pi * d := by
  change signedIncrement (circlePoint (2 * Real.pi * a))
      (circlePoint (2 * Real.pi * (a + d))) = _
  rw [mul_add]
  exact circle_increment_nonneg _ _ (by positivity) (by nlinarith [Real.pi_pos])

theorem anchor_edge {j : ℕ} (hj : j < w.outer) :
    orientedValue X.edge (j, (j + 1) % w.outer) =
      2 * Real.pi * X.arc ((j + 1) % w.outer) := by
  have hn : (j + 1) % w.outer < w.outer := Nat.mod_lt _ X.outer_pos
  have hs := X.owner_far hn
  have hfirst := sqDist_le_of_length X.radius_nonneg (X.boundary_right j hj)
  have hsecond := sqDist_le_of_length X.radius_nonneg (X.boundary_left _ hn)
  change orientedValue (fun e => signedIncrement (X.node e.1) (X.node e.2))
    (j, (j + 1) % w.outer) = _
  rw [oriented_common_disk X.node hs hfirst hsecond, X.anchor j hj, X.anchor _ hn]
  have ha := X.arc_nonneg hn
  have hb : X.arc ((j + 1) % w.outer) < 1 / 2 := by
    have hu := X.arc_upper _ hn
    change X.arc ((j + 1) % w.outer) ≤ (193 / 2000 : ℝ) at hu
    linarith
  by_cases he : j + 1 < w.outer
  · have hm : (j + 1) % w.outer = j + 1 := Nat.mod_eq_of_lt he
    rw [hm] at ha hb ⊢
    have ht : X.turn (j + 1 + 1) = X.turn (j + 1) + X.arc (j + 1) := by dsimp [arc]; ring
    rw [ht]
    exact boundary_increment_nonneg _ _ ha hb
  · have heq : j + 1 = w.outer := by omega
    have hm : (j + 1) % w.outer = 0 := by rw [heq]; exact Nat.mod_self _
    rw [hm] at ha hb ⊢
    rw [heq, X.period]
    have ht : X.turn 0 + 1 + X.arc 0 = X.turn 1 + 1 := by dsimp [arc]; ring
    have h := boundary_increment_nonneg (X.turn 0 + 1) (X.arc 0) ha hb
    rw [ht] at h
    simpa only [boundaryPoint_period_one, Nat.zero_add] using h

theorem anchor_cycle : value X.edge w.anchorCycle = 2 * Real.pi := by
  have hp : ((List.range w.outer).map (fun j => (j + 1) % w.outer)).Perm (List.range w.outer) := by
    rcases X.outer_count with h | h | h <;> rw [h] <;> native_decide
  unfold DiskCovering.N17.Lower.Classification.CollarChains.Word.anchorCycle value
  rw [sumOn_map]
  have he := sumOn_congr (List.range w.outer) (fun j hj => X.anchor_edge (List.mem_range.mp hj))
  rw [he, sumOn_mul]
  have hs : sumOn (List.range w.outer) (fun j => X.arc ((j + 1) % w.outer)) =
      sumOn (List.range w.outer) X.arc := by
    rw [← sumOn_map]
    exact (hp.map X.arc).sum_eq
  rw [hs, X.arc_sum, mul_one]

/-- The inner polygon winds positively once, derived from all actual
mixed faces and anchor rods. It is not chosen as a competing symmetry. -/
theorem winding (hw : w.windingCheck = true) :
    sumOn (List.range w.inner) X.delta = 1 := by
  have he := X.chain_identity hw
  rw [X.core_path hw, X.anchor_cycle] at he
  have hs : sumOn (List.range w.inner) (fun h => X.delta ((0 + h) % w.inner)) =
      sumOn (List.range w.inner) X.delta := by
    apply sumOn_congr
    intro h hh
    rw [zero_add, Nat.mod_eq_of_lt (List.mem_range.mp hh)]
  rw [hs] at he
  apply mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
  simpa only [mul_one] using he

theorem anchor_before {j : ℕ} (hj : j < w.outer) :
    X.node ((j + w.outer - 1) % w.outer) = boundaryPoint (X.turn j) := by
  have hp : (j + w.outer - 1) % w.outer < w.outer := Nat.mod_lt _ X.outer_pos
  rw [X.anchor _ hp]
  by_cases hj0 : j = 0
  · subst j
    have he : (0 + w.outer - 1) % w.outer + 1 = w.outer := by
      rw [previous_mod 0 w.outer X.outer_pos hj, ite_eq_left rfl, Nat.sub_add_cancel X.outer_pos]
    rw [he, X.period, boundaryPoint_period_one]
  · have he : (j + w.outer - 1) % w.outer + 1 = j := by
      rw [previous_mod j w.outer X.outer_pos hj, ite_eq_right hj0,
        Nat.sub_add_cancel (show 1 ≤ j by omega)]
    rw [he]

theorem anchor_left_rod {j : ℕ} (hj : j < w.outer) :
    length (vsub (boundaryPoint (X.turn j)) (X.owner j)) ≤ ρ := by
  have hp : (j + w.outer - 1) % w.outer < w.outer := Nat.mod_lt _ X.outer_pos
  have hn := previous_next j w.outer X.outer_pos hj
  have h := X.boundary_right _ hp
  rw [hn, X.anchor_before hj] at h
  exact h

theorem anchor_right_rod {j : ℕ} (hj : j < w.outer) :
    length (vsub (boundaryPoint (X.turn (j + 1))) (X.owner j)) ≤ ρ := by
  have h := X.boundary_left j hj
  rwa [X.anchor j hj] at h

theorem core_owner_rods (hw : w.windingCheck = true) {i : ℕ} (hi : i < w.inner) :
    length (vsub (X.core i) (X.owner (w.guard i))) ≤ 2 * ρ ∧
      length (vsub (X.core ((i + 1) % w.inner)) (X.owner (w.guard i))) ≤ 2 * ρ := by
  have h := X.bii_rods hw hi
  have hfirst := length_vsub_triangle (X.core i) (X.biiPoint i) (X.owner (w.guard i))
  have hsecond := length_vsub_triangle (X.core ((i + 1) % w.inner))
    (X.biiPoint i) (X.owner (w.guard i))
  rw [length_vsub_swap (X.core i) (X.biiPoint i)] at hfirst
  rw [length_vsub_swap (X.core ((i + 1) % w.inner)) (X.biiPoint i)] at hsecond
  constructor <;> linarith

def ownerArg (j : ℕ) (x : Point) : ℝ :=
  Complex.arg (pointComplex x / pointComplex (X.owner j))

theorem owner_chart {j a b : ℕ} (hj : j < w.outer)
    (ha : length (vsub (X.node a) (X.owner j)) ≤ 2 * ρ)
    (hb : length (vsub (X.node b) (X.owner j)) ≤ 2 * ρ) :
    orientedValue X.edge (a, b) = X.ownerArg j (X.node b) - X.ownerArg j (X.node a) := by
  have hρ0 := X.radius_nonneg
  have has := sqDist_le_of_length (by positivity : 0 ≤ 2 * ρ) ha
  have hbs := sqDist_le_of_length (by positivity : 0 ≤ 2 * ρ) hb
  change orientedValue (fun e => signedIncrement (X.node e.1) (X.node e.2)) (a, b) = _
  rw [oriented_common_disk X.node (X.owner_large_ball hj) has hbs,
    signedIncrement_common_disk (X.owner_large_ball hj) has hbs]
  rfl

theorem route_target_positive (hw : w.windingCheck = true) {i len : ℕ}
    (hi : i < w.inner) (hlen : 1 ≤ len) (hd : 0 < w.routeLength i len) :
    value X.edge (w.routeTarget i len) =
      X.ownerArg (w.guard i) (X.node (w.guard i)) -
        X.ownerArg (w.guard i) (X.core i) +
      2 * Real.pi * sumOn (List.range (w.routeLength i len - 1))
        (fun h => X.arc ((w.guard i + h + 1) % w.outer)) +
      (X.ownerArg (w.guard ((i + len - 1) % w.inner)) (X.core ((i + len) % w.inner)) -
        X.ownerArg (w.guard ((i + len - 1) % w.inner))
          (X.node ((w.guard ((i + len - 1) % w.inner) + w.outer - 1) % w.outer))) := by
  let last := (i + len - 1) % w.inner
  have hl : last < w.inner := Nat.mod_lt _ X.inner_pos
  have hn : (last + 1) % w.inner = (i + len) % w.inner :=
    pred_mod_next (i + len) w.inner (by omega)
  have hg₀ := (X.bii_rods hw hi).1
  have hg₁ := (X.bii_rods hw hl).1
  have hfirst := (X.core_owner_rods hw hi).1
  have hlast := (X.core_owner_rods hw hl).2
  rw [hn] at hlast
  have hρ0 := X.radius_nonneg
  have hself (j : ℕ) : length (vsub (X.owner j) (X.owner j)) ≤ 2 * ρ := by
    simpa [vsub, length, sqNorm] using (by positivity : (0 : ℝ) ≤ 2 * ρ)
  have hq₀ : length (vsub (X.node (w.guard i)) (X.owner (w.guard i))) ≤ 2 * ρ :=
    (X.boundary_left _ hg₀).trans (by linarith [X.radius_nonneg])
  have hq₁ : length (vsub (X.node ((w.guard last + w.outer - 1) % w.outer))
      (X.owner (w.guard last))) ≤ 2 * ρ := by
    rw [X.anchor_before hg₁]
    exact (X.anchor_left_rod hg₁).trans (by linarith [X.radius_nonneg])
  have hmiddle : value X.edge
      ((List.range (w.routeLength i len - 1)).map
        (fun h => ((w.guard i + h) % w.outer, (w.guard i + h + 1) % w.outer))) =
      2 * Real.pi * sumOn (List.range (w.routeLength i len - 1))
        (fun h => X.arc ((w.guard i + h + 1) % w.outer)) := by
    unfold value
    rw [sumOn_map, ← sumOn_mul]
    apply sumOn_congr
    intro h _
    have hm := mod_add_one (w.guard i + h) w.outer
    simpa only [hm] using X.anchor_edge (Nat.mod_lt (w.guard i + h) X.outer_pos)
  unfold DiskCovering.N17.Lower.Classification.CollarChains.Word.routeTarget
  rw [ite_eq_right (ne_of_gt hd), value_append, value_append, hmiddle]
  simp only [value, sumOn_cons, sumOn_nil, add_zero]
  rw [X.owner_chart hg₀ hfirst (hself _), X.owner_chart hg₀ (hself _) hq₀,
    X.owner_chart hg₁ hq₁ (hself _), X.owner_chart hg₁ (hself _) hlast]
  dsimp [last, core]
  ring

theorem route_identity (hw : w.windingCheck = true) {i len : ℕ}
    (hi : i < w.inner) (hlen : 1 ≤ len) (hd : 0 < w.routeLength i len)
    (hc : w.routeCheck i len = true) :
    sumOn (List.range len) (fun h => X.delta ((i + h) % w.inner)) =
      (X.ownerArg (w.guard i) (boundaryPoint (X.turn (w.guard i + 1))) -
        X.ownerArg (w.guard i) (X.core i)) / (2 * Real.pi) +
      sumOn (List.range (w.routeLength i len - 1))
        (fun h => X.arc ((w.guard i + h + 1) % w.outer)) +
      (X.ownerArg (w.guard ((i + len - 1) % w.inner)) (X.core ((i + len) % w.inner)) -
        X.ownerArg (w.guard ((i + len - 1) % w.inner))
          (boundaryPoint (X.turn (w.guard ((i + len - 1) % w.inner))))) / (2 * Real.pi) := by
  have h := X.chain_identity hc
  rw [X.core_path hw, X.route_target_positive hw hi hlen hd] at h
  rw [X.anchor _ (X.bii_rods hw hi).1,
    X.anchor_before (X.bii_rods hw (Nat.mod_lt _ X.inner_pos)).1] at h
  field_simp [ne_of_gt Real.pi_pos]
  nlinarith [h]

theorem complex_rod {a b : Point} {r : ℝ} (h : length (vsub a b) ≤ r) :
    ‖pointComplex a - pointComplex b‖ ≤ r := by
  rwa [pointComplex_sub, pointComplex_norm]

include X in
theorem radius_actual : ρ < (U : ℝ) := by rw [cast_U]; exact X.radius_upper

theorem arc_bounds {j : ℕ} (hj : j < w.outer) :
    0 ≤ X.arc j ∧ X.arc j ≤ (193 / 2000 : ℝ) :=
  ⟨X.arc_nonneg hj, X.arc_upper j hj⟩

theorem f_price (hw : w.windingCheck = true) {i : ℕ} (hi : i < w.inner)
    {p : Price} (hp : p ∈ actualPrices) (hk : p.kind = .f) :
    X.delta i + (p.price : ℝ) * X.arc (w.guard i) ≤ (p.upper : ℝ) := by
  have h := X.bii_rods hw hi
  apply f_primitive hp hk (pointComplex (X.biiPoint i)) (pointComplex (X.owner (w.guard i)))
    (θ₀ := 2 * Real.pi * X.turn (w.guard i))
    (θ₁ := 2 * Real.pi * X.turn (w.guard i + 1))
    X.radius_nonneg X.radius_actual (X.arc_bounds h.1)
  · dsimp [arc]
    ring
  · exact complex_rod (X.anchor_left_rod h.1)
  · exact complex_rod (X.anchor_right_rod h.1)
  · exact complex_rod ((length_vsub_swap _ _).trans_le h.2.1)
  · exact complex_rod ((length_vsub_swap _ _).trans_le h.2.2.1)
  · exact complex_rod h.2.2.2

def window (i : ℕ) : ℝ := ownerWindow ‖pointComplex (X.owner (w.guard i))‖

theorem g_price (hw : w.windingCheck = true) {i : ℕ} (hi : i < w.inner)
    {p : Price} (hp : p ∈ actualPrices) (hk : p.kind = .g) (hs : 1 ≤ p.price) :
    X.window i + ((p.price : ℝ) - 1) * X.arc (w.guard i) ≤ (p.upper : ℝ) := by
  have h := X.bii_rods hw hi
  have hsR : (1 : ℝ) ≤ (p.price : ℝ) := by exact_mod_cast hs
  have hg := g_window_price hp hk (pointComplex (X.owner (w.guard i)))
    (k := ((p.price : ℝ) - 1) / 2) (a := X.arc (w.guard i))
    (by linarith) (by ring)
    ⟨(X.arc_bounds h.1).1, (X.arc_bounds h.1).2.trans (by norm_num)⟩
    (show 2 * Real.pi * X.turn (w.guard i + 1) - 2 * Real.pi * X.turn (w.guard i) =
      2 * Real.pi * X.arc (w.guard i) by dsimp [arc]; ring)
    ((complex_rod (X.anchor_left_rod h.1)).trans X.radius_actual.le)
    ((complex_rod (X.anchor_right_rod h.1)).trans X.radius_actual.le)
  dsimp [window]
  nlinarith [hg]

theorem route_bound (hw : w.windingCheck = true) {i len : ℕ}
    (hi : i < w.inner) (hlen : 1 ≤ len) (hd : 0 < w.routeLength i len)
    (hc : w.routeCheck i len = true) :
    sumOn (List.range len) (fun h => X.delta ((i + h) % w.inner)) ≤
      X.window i / 2 + X.window ((i + len - 1) % w.inner) / 2 +
      sumOn (List.range (w.routeLength i len - 1))
        (fun h => X.arc ((w.guard i + h + 1) % w.outer)) := by
  let last := (i + len - 1) % w.inner
  have hl : last < w.inner := Nat.mod_lt _ X.inner_pos
  have hn : (last + 1) % w.inner = (i + len) % w.inner :=
    pred_mod_next (i + len) w.inner (by omega)
  have hg₀ := (X.bii_rods hw hi).1
  have hg₁ := (X.bii_rods hw hl).1
  have hf := endpoint_window X.radius_nonneg X.radius_actual
    (pointComplex_circle_norm (2 * Real.pi * X.turn (w.guard i + 1)))
    (complex_rod (X.anchor_right_rod hg₀))
    (complex_rod (X.core_owner_rods hw hi).1)
  have hend := (X.core_owner_rods hw hl).2
  rw [hn] at hend
  have he := endpoint_window X.radius_nonneg X.radius_actual
    (pointComplex_circle_norm (2 * Real.pi * X.turn (w.guard last)))
    (complex_rod (X.anchor_left_rod hg₁)) (complex_rod hend)
  have hf' := (abs_le.mp hf).2
  have he' := (abs_le.mp he).1
  have hroute := X.route_identity hw hi hlen hd hc
  dsimp [window, ownerArg, last, boundaryPoint] at *
  rw [hroute]
  have hπ : 0 < 2 * Real.pi := by positivity
  dsimp only [circlePoint] at hf' he'
  have hfirst := div_le_div_of_nonneg_right hf' hπ.le
  have hlast := div_le_div_of_nonneg_right (show
      Complex.arg (pointComplex (X.core ((i + len) % w.inner)) /
        pointComplex (X.owner (w.guard ((i + len - 1) % w.inner)))) -
      Complex.arg (pointComplex (boundaryPoint (X.turn (w.guard ((i + len - 1) % w.inner)))) /
        pointComplex (X.owner (w.guard ((i + len - 1) % w.inner)))) ≤
      Real.pi * ownerWindow ‖pointComplex (X.owner (w.guard ((i + len - 1) % w.inner)))‖ by
        dsimp only [boundaryPoint]; linarith) hπ.le
  have hhalf (v : ℝ) : Real.pi * v / (2 * Real.pi) = v / 2 := by
    field_simp [ne_of_gt Real.pi_pos]
  rw [hhalf] at hfirst hlast
  dsimp only [boundaryPoint] at hlast
  linarith

theorem owner_net_bound {j : ℕ} (hj : j < w.outer) {x y : Point}
    (hx : length (vsub x (X.owner j)) ≤ 2 * ρ)
    (hy : length (vsub y (X.owner j)) ≤ 2 * ρ) :
    (X.ownerArg j y - X.ownerArg j x) / (2 * Real.pi) ≤
      radialValue .g ‖pointComplex (X.owner j)‖ := by
  let b := pointComplex (X.owner j)
  have hb := owner_norm_gt_two_U
    (pointComplex_circle_norm (2 * Real.pi * X.turn j)) X.radius_actual
    (complex_rod (X.anchor_left_rod hj))
  have hb0 : 0 < ‖b‖ := by dsimp [b]; nlinarith [show (0 : ℝ) < (U : ℝ) by norm_num [U]]
  have hbne : b ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hb0)
  have hx' := complex_rod hx
  have hy' := complex_rod hy
  have hne (z : Point) (hz : ‖pointComplex z - b‖ ≤ 2 * ρ) : pointComplex z ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg] at hz
    nlinarith [X.radius_actual]
  have hxa := owner_close_angle X.radius_nonneg X.radius_actual hb hx'
  have hya := owner_close_angle X.radius_nonneg X.radius_actual hb hy'
  rw [Complex.angle_eq_abs_arg (hne x hx') hbne] at hxa
  rw [Complex.angle_eq_abs_arg (hne y hy') hbne] at hya
  have hax := (abs_lt.mp hxa).1
  have hay := (abs_lt.mp hya).2
  dsimp [ownerArg, radialValue, b] at *
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  have he (a : ℝ) : a / Real.pi * (2 * Real.pi) = 2 * a := by
    field_simp [ne_of_gt Real.pi_pos]
  rw [he]
  linarith

theorem same_guard_price (hw : w.windingCheck = true) {i len : ℕ}
    (hi : i < w.inner) (hlen : 1 ≤ len) (hd : w.routeLength i len = 0)
    (hg : w.guard ((i + len - 1) % w.inner) = w.guard i)
    (hc : w.routeCheck i len = true)
    {p : Price} (hp : p ∈ actualPrices) (hk : p.kind = .g) :
    sumOn (List.range len) (fun h => X.delta ((i + h) % w.inner)) +
      (p.price : ℝ) * X.arc (w.guard i) ≤ (p.upper : ℝ) := by
  let last := (i + len - 1) % w.inner
  have hl : last < w.inner := Nat.mod_lt _ X.inner_pos
  have hn : (last + 1) % w.inner = (i + len) % w.inner :=
    pred_mod_next (i + len) w.inner (by omega)
  have hj := (X.bii_rods hw hi).1
  have hx := (X.core_owner_rods hw hi).1
  have hy := (X.core_owner_rods hw hl).2
  rw [hn, show w.guard last = w.guard i from hg] at hy
  have hρ0 := X.radius_nonneg
  have hself : length (vsub (X.owner (w.guard i)) (X.owner (w.guard i))) ≤ 2 * ρ := by
    simpa [vsub, length, sqNorm] using (by positivity : (0 : ℝ) ≤ 2 * ρ)
  have hchain := X.chain_identity hc
  rw [X.core_path hw] at hchain
  simp only [DiskCovering.N17.Lower.Classification.CollarChains.Word.routeTarget, hd, ite_true, hg, value, sumOn_cons, sumOn_nil, add_zero] at hchain
  rw [X.owner_chart hj hx hself, X.owner_chart hj hself hy] at hchain
  have he : sumOn (List.range len) (fun h => X.delta ((i + h) % w.inner)) =
      (X.ownerArg (w.guard i) (X.core ((i + len) % w.inner)) -
        X.ownerArg (w.guard i) (X.core i)) / (2 * Real.pi) := by
    apply (eq_div_iff (by positivity : 2 * Real.pi ≠ 0)).2
    dsimp only [core, owner] at hchain ⊢
    linarith [hchain]
  have hnet := X.owner_net_bound hj hx hy
  have ha := X.arc_bounds hj
  have hgeom := two_circle_anchor_conditions (pointComplex (X.owner (w.guard i)))
    ⟨ha.1, ha.2.trans (by norm_num)⟩
    (show 2 * Real.pi * X.turn (w.guard i + 1) - 2 * Real.pi * X.turn (w.guard i) =
      2 * Real.pi * X.arc (w.guard i) by dsimp [arc]; ring)
    ((complex_rod (X.anchor_left_rod hj)).trans X.radius_actual.le)
    ((complex_rod (X.anchor_right_rod hj)).trans X.radius_actual.le)
  have hprice := all_actual_prices hp (a := X.arc (w.guard i))
    (r := ‖pointComplex (X.owner (w.guard i))‖)
    (by simpa [hk, domainEnd] using ha) (by simpa [hk, RadialConditions] using hgeom)
  rw [hk] at hprice
  rw [he]
  linarith

theorem open_arcs_disjoint {i j : ℕ} (hi : i < w.outer) (hj : j < w.outer)
    (hne : i ≠ j) {u v : ℝ} (hu : u ∈ Set.Ioo (X.turn i) (X.turn (i + 1)))
    (hv : v ∈ Set.Ioo (X.turn j) (X.turn (j + 1))) :
    boundaryPoint u ≠ boundaryPoint v := by
  have hglobal (a : ℕ) (ha : a < w.outer) (t : ℝ)
      (ht : t ∈ Set.Ioo (X.turn a) (X.turn (a + 1))) :
      X.turn 0 < t ∧ t < X.turn w.outer := by
    have hlo := X.ordered 0 a (by omega) (by omega)
    have hhi := X.ordered (a + 1) w.outer (by omega) le_rfl
    constructor <;> linarith [ht.1, ht.2]
  have forward (a b : ℕ) (ha : a < w.outer) (hb : b < w.outer) (hab : a < b)
      (s t : ℝ) (hs : s ∈ Set.Ioo (X.turn a) (X.turn (a + 1)))
      (ht : t ∈ Set.Ioo (X.turn b) (X.turn (b + 1))) : boundaryPoint s ≠ boundaryPoint t := by
    have hbetween := X.ordered (a + 1) b (by omega) (by omega)
    have hst : s < t := by linarith [hs.2, ht.1]
    have hs' := hglobal a ha s hs
    have ht' := hglobal b hb t ht
    have hspan : t - s < 1 := by linarith [X.period]
    exact boundaryPoint_ne_of_lt_of_lt_one hst hspan
  by_cases hlt : i < j
  · exact forward i j hi hj hlt u v hu hv
  · exact Ne.symm (forward j i hj hi (by omega) v u hv hu)

theorem sumOn_toFinset (ns : List ℕ) (hn : ns.Nodup) (f : ℕ → ℝ) :
    sumOn ns f = ∑ j ∈ ns.toFinset, f j := by
  classical
  induction ns with
  | nil => simp [sumOn]
  | cons j ns ih =>
      have h := List.nodup_cons.mp hn
      simp only [sumOn_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa only [List.mem_toFinset] using h.1), ih h.2]

theorem common_neighbor_budget (ns : List ℕ) (hn : ns.Nodup) (c : Point)
    (hindex : ∀ j ∈ ns, j < w.outer)
    (hclose : ∀ j ∈ ns, length (vsub c (X.owner j)) ≤ 2 * ρ) :
    sumOn ns X.arc < (3533 / 10000 : ℝ) := by
  classical
  have hρ0 := X.radius_nonneg
  let S := ns.toFinset
  let lo : ℕ → ℝ := fun j => 2 * Real.pi * X.turn j
  let hi : ℕ → ℝ := fun j => 2 * Real.pi * X.turn (j + 1)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hmem (j : ℕ) (hj : j ∈ S) : j ∈ ns := List.mem_toFinset.mp hj
  have hshort (j : ℕ) (hj : j ∈ S) : hi j - lo j ≤ Real.pi / 3 := by
    have h := X.arc_upper j (hindex j (hmem j hj))
    dsimp [lo, hi]
    norm_num [arcTurnCap] at h
    nlinarith [Real.pi_pos]
  have hanchor (j : ℕ) (hj : j ∈ S) (a : Point)
      (ha : length (vsub a (X.owner j)) ≤ ρ) : sqDist c a ≤ 4 * (3 * ρ / 2)^2 := by
    have ht := length_vsub_triangle c (X.owner j) a
    rw [length_vsub_swap (X.owner j) a] at ht
    have hd : length (vsub c a) ≤ 3 * ρ := by linarith [hclose j (hmem j hj)]
    have hs := length_sq (vsub c a)
    change length (vsub c a)^2 = sqDist c a at hs
    nlinarith [length_nonneg (vsub c a), X.radius_nonneg]
  have hlo (j : ℕ) (hj : j ∈ S) : sqDist c (unitPoint (lo j)) ≤ 4 * (3 * ρ / 2)^2 := by
    dsimp [lo]
    rw [unitPoint_two_pi_turn]
    exact hanchor j hj _ (X.anchor_left_rod (hindex j (hmem j hj)))
  have hhi (j : ℕ) (hj : j ∈ S) : sqDist c (unitPoint (hi j)) ≤ 4 * (3 * ρ / 2)^2 := by
    dsimp [hi]
    rw [unitPoint_two_pi_turn]
    exact hanchor j hj _ (X.anchor_right_rod (hindex j (hmem j hj)))
  have hdisjoint (i : ℕ) (hiS : i ∈ S) (j : ℕ) (hjS : j ∈ S) (hij : i ≠ j) :
      CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j) := by
    intro u hu v hv
    have hu' : u / (2 * Real.pi) ∈ Set.Ioo (X.turn i) (X.turn (i + 1)) := by
      constructor
      · apply (lt_div_iff₀ hπ).mpr
        simpa [lo, mul_comm] using hu.1
      · apply (div_lt_iff₀ hπ).mpr
        simpa [hi, mul_comm] using hu.2
    have hv' : v / (2 * Real.pi) ∈ Set.Ioo (X.turn j) (X.turn (j + 1)) := by
      constructor
      · apply (lt_div_iff₀ hπ).mpr
        simpa [lo, mul_comm] using hv.1
      · apply (div_lt_iff₀ hπ).mpr
        simpa [hi, mul_comm] using hv.2
    simpa only [boundaryPoint_div_two_pi] using
      X.open_arcs_disjoint (hindex i (hmem i hiS)) (hindex j (hmem j hjS)) hij hu' hv'
  have hcap := DiskCovering.N17.Lower.Classification.ActualFanResources.finite_arc_half_lengths_le_nonneg S lo hi
    (by positivity : 0 ≤ 3 * ρ / 2) (by linarith [X.small])
    (fun j hj => mul_le_mul_of_nonneg_left
      (X.ordered j (j + 1) (by omega) (by have h := hindex j (hmem j hj); omega)) hπ.le)
    hshort hlo hhi hdisjoint
  have he : (∑ j ∈ S, (hi j - lo j)) = 2 * Real.pi * (∑ j ∈ S, X.arc j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [hi, lo, arc]
    ring
  rw [he, show 2 * (3 * ρ / 2) = 3 * ρ by ring] at hcap
  have hasin := DiskCovering.N17.Lower.Classification.ActualFanResources.three_radius_arcsin_lt X.radius_nonneg X.radius_upper.le
  rw [sumOn_toFinset ns hn]
  change (∑ j ∈ S, X.arc j) < _
  nlinarith [hcap, hasin, Real.pi_pos]

theorem mixed_neighbor_close {i j : ℕ} {f : Face} (hf : f ∈ w.mixedFaces)
    (hi : w.outer + i ∈ faceVertices f) (hj : j ∈ faceVertices f) :
    length (vsub (X.core i) (X.owner j)) ≤ 2 * ρ := by
  have hfirst := X.face_rod f hf (w.outer + i) hi
  have hlast := X.face_rod f hf j hj
  have ht := length_vsub_triangle (X.node (w.outer + (w.outer + i)))
    (X.facePoint f) (X.node (w.outer + j))
  rw [length_vsub_swap (X.node (w.outer + (w.outer + i))) (X.facePoint f)] at ht
  have h : length (vsub (X.node (w.outer + (w.outer + i))) (X.node (w.outer + j))) ≤ 2 * ρ := by
    linarith
  simpa [core, owner, DiskCovering.N17.Lower.Classification.CollarChains.Word.coreNode, DiskCovering.N17.Lower.Classification.CollarChains.Word.ownerNode, two_mul, Nat.add_assoc] using h

def earLeft (_X : Realization w ρ) (m : ℕ) : ℕ := (m + w.outer - 1) % w.outer
def earRight (_X : Realization w ρ) (m : ℕ) : ℕ := (m + 1) % w.outer
def earOwners (m : ℕ) : List ℕ := [X.earLeft m, m, X.earRight m]
def earFace (m : ℕ) : Face := sortedFace (X.earLeft m) m (X.earRight m)
def earArc (m : ℕ) : ℝ := sumOn (X.earOwners m) X.arc
def earFinish (m : ℕ) : ℝ := X.turn (X.earRight m + 1) +
  if X.earRight m + 1 < X.earLeft m then 1 else 0

theorem ear_arc_forward {m : ℕ} (hm : m < w.outer) :
    X.earArc m = X.earFinish m - X.turn (X.earLeft m) := by
  have hp := X.period
  unfold earArc earOwners earFinish earLeft earRight arc sumOn
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases X.outer_count with hb | hb | hb <;>
    rw [hb] at hm hp ⊢ <;> interval_cases m <;>
    norm_num at * <;> linarith

theorem ear_finish_point (m : ℕ) :
    boundaryPoint (X.earFinish m) = boundaryPoint (X.turn (X.earRight m + 1)) := by
  unfold earFinish
  split_ifs
  · exact boundaryPoint_period_one _
  · simp

theorem ear_arc_bounds {m : ℕ} (hm : m < w.outer) :
    0 ≤ X.earArc m ∧ X.earArc m ≤ 3 * (193 / 2000 : ℝ) := by
  have hl := X.arc_bounds (Nat.mod_lt (m + w.outer - 1) X.outer_pos)
  have hr := X.arc_bounds (Nat.mod_lt (m + 1) X.outer_pos)
  have hc := X.arc_bounds hm
  dsimp [earArc, earOwners, earLeft, earRight, sumOn]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  constructor <;> linarith

theorem ear_owner_rods {m : ℕ} (_hm : m < w.outer)
    (hf : X.earFace m ∈ w.mixedFaces)
    (hv : ∀ j ∈ X.earOwners m, j ∈ faceVertices (X.earFace m)) :
    length (vsub (boundaryPoint (X.turn (X.earLeft m))) (X.owner (X.earLeft m))) ≤ ρ ∧
    length (vsub (boundaryPoint (X.earFinish m)) (X.owner (X.earRight m))) ≤ ρ ∧
    length (vsub (boundaryPoint (X.earFinish m)) (X.owner (X.earLeft m))) ≤ 3 * ρ ∧
    length (vsub (boundaryPoint (X.turn (X.earLeft m))) (X.owner (X.earRight m))) ≤ 3 * ρ := by
  have hl : X.earLeft m < w.outer := Nat.mod_lt _ X.outer_pos
  have hr : X.earRight m < w.outer := Nat.mod_lt _ X.outer_pos
  have hnearL := X.anchor_left_rod hl
  have hnearR := X.anchor_right_rod hr
  have hwL := X.face_rod (X.earFace m) hf (X.earLeft m) (hv _ (by simp [earOwners]))
  have hwR := X.face_rod (X.earFace m) hf (X.earRight m) (hv _ (by simp [earOwners]))
  change length (vsub (X.facePoint (X.earFace m)) (X.owner (X.earLeft m))) ≤ ρ at hwL
  change length (vsub (X.facePoint (X.earFace m)) (X.owner (X.earRight m))) ≤ ρ at hwR
  have htri := length_vsub_triangle (X.owner (X.earLeft m)) (X.facePoint (X.earFace m))
    (X.owner (X.earRight m))
  rw [length_vsub_swap (X.owner (X.earLeft m)) (X.facePoint (X.earFace m))] at htri
  have hbetween : length (vsub (X.owner (X.earLeft m)) (X.owner (X.earRight m))) ≤ 2 * ρ := by
    linarith
  have hfarL := length_vsub_triangle (boundaryPoint (X.turn (X.earRight m + 1)))
    (X.owner (X.earRight m)) (X.owner (X.earLeft m))
  rw [length_vsub_swap (X.owner (X.earRight m)) (X.owner (X.earLeft m))] at hfarL
  have hfarR := length_vsub_triangle (boundaryPoint (X.turn (X.earLeft m)))
    (X.owner (X.earLeft m)) (X.owner (X.earRight m))
  rw [X.ear_finish_point]
  exact ⟨hnearL, hnearR, by linarith, by linarith⟩

theorem ear_arc_bound {m : ℕ} (hm : m < w.outer)
    (hf : X.earFace m ∈ w.mixedFaces)
    (hv : ∀ j ∈ X.earOwners m, j ∈ faceVertices (X.earFace m)) :
    X.earArc m < (2037 / 10000 : ℝ) := by
  have h := X.ear_owner_rods hm hf hv
  have htri := length_vsub_triangle (boundaryPoint (X.turn (X.earLeft m)))
    (X.owner (X.earLeft m)) (boundaryPoint (X.earFinish m))
  rw [length_vsub_swap (X.owner (X.earLeft m)) (boundaryPoint (X.earFinish m))] at htri
  have hlength : length (vsub (boundaryPoint (X.turn (X.earLeft m)))
      (boundaryPoint (X.earFinish m))) ≤ 4 * ρ := by linarith [h.1, h.2.2.1]
  have ha := X.ear_arc_bounds hm
  have hs := four_rod_short_arc ρ (X.turn (X.earLeft m)) (X.earFinish m) X.radius_upper.le
    (by rw [← X.ear_arc_forward hm]; exact ha.1)
    (by rw [← X.ear_arc_forward hm]; linarith [ha.2])
    (by rw [← X.ear_arc_forward hm]; linarith [ha.2]) hlength
  rw [← X.ear_arc_forward hm] at hs
  norm_num at hs ⊢
  exact hs

end Realization
end
end DiskCovering.N17.Lower.Classification.CollarChains
