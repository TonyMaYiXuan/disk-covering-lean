module

public import DiskCovering.N16.Lower.Classification.ActualDirectedBoundary
public import DiskCovering.N16.Lower.Classification.AngleTriangle

@[expose] public section

/-! A formal antisymmetric angle weight for cancellation before assigning
principal angles to the retained, geometrically supported edges. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length length_nonneg length_sq sqNorm vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

/-- A total antisymmetric weight, even when a discarded edge passes through
the origin. On an edge in a short disk away from the origin it is its true
principal signed angle. -/
def boundaryAngleWeight {m : ℕ} (centers : Fin m → Point)
    (e : Fin m × Fin m) : ℝ :=
  if e.1 < e.2 then signedIncrement (centers e.1) (centers e.2)
  else if e.2 < e.1 then -signedIncrement (centers e.2) (centers e.1)
  else 0

theorem boundaryAngleWeight_swap {m : ℕ} (centers : Fin m → Point)
    (e : Fin m × Fin m) :
    boundaryAngleWeight centers e.swap = -boundaryAngleWeight centers e := by
  rcases e with ⟨i,j⟩
  rcases lt_trichotomy i j with h | h | h
  · simp [boundaryAngleWeight, h, not_lt_of_gt h]
  · subst j
    simp [boundaryAngleWeight]
  · simp [boundaryAngleWeight, h, not_lt_of_gt h]

theorem boundaryAngleWeight_eq_signed {m : ℕ} (centers : Fin m → Point)
    (e : Fin m × Fin m) (hne : e.1 ≠ e.2) {b : Point} {r : ℝ}
    (hb : r^2 < sqNorm b) (hx : sqDist (centers e.1) b ≤ r^2)
    (hy : sqDist (centers e.2) b ≤ r^2) :
    boundaryAngleWeight centers e = signedIncrement (centers e.1) (centers e.2) := by
  rcases e with ⟨i,j⟩
  rcases lt_trichotomy i j with h | h | h
  · simp [boundaryAngleWeight, h]
  · exact (hne h).elim
  · have hxy := signedIncrement_common_disk hb hx hy
    have hyx := signedIncrement_common_disk hb hy hx
    simp only [boundaryAngleWeight, not_lt_of_gt h, ite_false, h, ite_true]
    linarith

/-- Any segment contained in a short disk avoiding zero also avoids zero. -/
theorem segment_avoids_origin_of_common_disk {x y b : Point} {r : ℝ}
    (hb : r^2 < sqNorm b) (hx : sqDist x b ≤ r^2)
    (hy : sqDist y b ≤ r^2) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    vadd (vsmul (1-t) x) (vsmul t y) ≠ (0,0) := by
  have hcoeff : 0 ≤ 1-t := by linarith
  have hdist : 0 ≤ sqDist x y := by dsimp [sqDist]; positivity
  have hsub : 0 ≤ t * (1-t) * sqDist x y :=
    mul_nonneg (mul_nonneg ht hcoeff) hdist
  have hx' := mul_le_mul_of_nonneg_left hx hcoeff
  have hy' := mul_le_mul_of_nonneg_left hy ht
  have hid : sqDist (vadd (vsmul (1-t) x) (vsmul t y)) b =
      (1-t)*sqDist x b + t*sqDist y b - t*(1-t)*sqDist x y := by
    dsimp [sqDist, vadd, vsmul]
    ring
  intro hzero
  rw [hzero] at hid
  have hzeroDist : sqDist (0,0) b = sqNorm b := by dsimp [sqDist, sqNorm]; ring
  rw [hzeroDist] at hid
  nlinarith

/-- The antisymmetric boundary weight of any actual positive face contained
in a short disk away from the origin is zero. -/
theorem VoronoiFace.boundary_angle_weight_zero {m : ℕ}
    {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) {b : Point} {r : ℝ}
    (hb : r^2 < sqNorm b)
    (hball : ∀ i ∈ f.val, sqDist (centers i) b ≤ r^2) :
    (∑ e ∈ f.positiveEdges, boundaryAngleWeight centers e) = 0 := by
  classical
  have hweights : (∑ e ∈ f.positiveEdges, boundaryAngleWeight centers e) =
      ∑ e ∈ f.positiveEdges, signedIncrement (centers e.1) (centers e.2) := by
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨hne, _, _, _, hi, hj, _, _⟩ := f.positive_edge_side hnoThree e he
    exact boundaryAngleWeight_eq_signed centers e hne hb (hball _ hi) (hball _ hj)
  rw [hweights]
  let a := f.labels 0
  let x := f.positiveSecond
  let y := f.positiveThird
  have hd := f.positive_labels
  have hAXXY : (a,x) ≠ (x,y) := fun h => hd.1 (congrArg Prod.fst h)
  have hAXYA : (a,x) ≠ (y,a) := fun h => hd.2.2.1 (congrArg Prod.fst h)
  have hXY : (x,y) ≠ (y,a) := fun h => hd.2.1 (congrArg Prod.fst h)
  have hzero := triangle_signedIncrement_zero hb
    (hball a hd.2.2.2.1) (hball x hd.2.2.2.2.1) (hball y hd.2.2.2.2.2)
  simpa [VoronoiFace.positiveEdges, a, x, y,
    hAXXY, hAXYA, hXY, add_assoc] using hzero

/-- A face meeting an actual unit-circle owner has zero angle weight: its
real circumcenter witness and all three sites lie in one origin-free disk. -/
theorem VoronoiFace.boundary_angle_weight_zero_of_contact {m : ℕ}
    {centers : Fin m → Point} {r : ℝ}
    (hcover : covers m centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hsmall : 3*r < 1) (f : VoronoiFace centers)
    {i : Fin m} (hi : i ∈ f.val) {q : Point} (hq : sqNorm q = 1)
    (hcell : VoronoiCell centers i q) :
    (∑ e ∈ f.positiveEdges, boundaryAngleWeight centers e) = 0 := by
  have hsq := cell_distance_le hcover hcell
  have hlength : length (vsub q (centers i))^2 = sqDist q (centers i) := by
    rw [length_sq]
    dsimp [sqDist, sqNorm, vsub]
  have hqb : length (vsub q (centers i)) ≤ r := by
    nlinarith [length_nonneg (vsub q (centers i)), hcover.1]
  have hrods := f.witness_rods hcover hnoThree hnoFour hnoBoundary
  have hfar := boundary_supported_witness_far hq hcover.1 hsmall hqb (hrods.2 i hi)
  apply f.boundary_angle_weight_zero hnoThree hfar
  intro j hj
  have hrod := hrods.2 j hj
  have hlen : length (vsub f.witness (centers j))^2 =
      sqDist (centers j) f.witness := by
    rw [length_sq]
    dsimp [sqDist, sqNorm, vsub]
    ring
  nlinarith [length_nonneg (vsub f.witness (centers j)), hcover.1]

/-- Zero-weight faces may be removed before the retained directed boundary
is interpreted geometrically. -/
theorem actualDirectedBoundary_sum_filter {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (VoronoiFace centers)) (p : VoronoiFace centers → Prop)
    [DecidablePred p] (w : Fin m × Fin m → ℝ) (hw : ∀ e, w e.swap = -w e)
    (hzero : ∀ f ∈ faces, ¬p f → ∑ e ∈ f.positiveEdges, w e = 0) :
    (∑ e ∈ actualDirectedBoundary faces, w e) =
      ∑ e ∈ actualDirectedBoundary (faces.filter p), w e := by
  rw [actualDirectedBoundary_sum hinj hnoThree hnoFour hnoBoundary faces w hw,
    actualDirectedBoundary_sum hinj hnoThree hnoFour hnoBoundary (faces.filter p) w hw]
  symm
  apply Finset.sum_subset (Finset.filter_subset p faces)
  intro f hf hnot
  apply hzero f hf
  intro hp
  exact hnot (Finset.mem_filter.mpr ⟨hf, hp⟩)

/-- Actual faces with no site owning any point of the unit circle. -/
def innerVoronoiFaces {m : ℕ} (centers : Fin m → Point) :
    Finset (VoronoiFace centers) := by
  classical
  exact Finset.univ.filter fun f =>
    ∀ i ∈ f.val, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers i q

/-- The true III-face boundary has the same total antisymmetric angle weight
as the boundary of all actual faces. No condition is imposed on canceled
III–III edges, which can pass through the origin. -/
theorem innerVoronoiFaces_boundary_angle_sum {m : ℕ}
    {centers : Fin m → Point} {r : ℝ}
    (hcover : covers m centers r) (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hsmall : 3*r < 1) :
    (∑ e ∈ actualDirectedBoundary (Finset.univ : Finset (VoronoiFace centers)),
      boundaryAngleWeight centers e) =
      ∑ e ∈ actualDirectedBoundary (innerVoronoiFaces centers),
        boundaryAngleWeight centers e := by
  classical
  apply actualDirectedBoundary_sum_filter hinj hnoThree hnoFour hnoBoundary
    Finset.univ (fun f => ∀ i ∈ f.val,
      ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers i q)
    (boundaryAngleWeight centers) (boundaryAngleWeight_swap centers)
  intro f _ hnot
  push Not at hnot
  obtain ⟨i, hi, q, hq, hcell⟩ := hnot
  exact f.boundary_angle_weight_zero_of_contact hcover hnoThree hnoFour
    hnoBoundary hsmall hi hq hcell

end
end DiskCovering.N16.Lower.Classification
