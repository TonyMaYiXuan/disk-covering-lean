module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiBoundary
public import DiskCovering.Geometry.FiniteComplex.FiniteHullSeparation
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

@[expose] public section

namespace DiskCovering

open UnitDiskVoronoi TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

namespace RadialStrictVoronoiCover

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hthird : D.rho < 1 / 3)

theorem labels_nonempty : (Finset.univ : Finset (Fin D.m)).Nonempty :=
  ⟨⟨0, D.positive⟩, Finset.mem_univ _⟩

def affineTerm (x : Point) (i : Fin D.m) (p : Point) : ℝ :=
  2 * dot p (vsub (D.center i) x) - sqNorm (D.center i)

def affineEnvelope (x p : Point) : ℝ :=
  Finset.univ.sup' D.labels_nonempty (fun i => D.affineTerm x i p)

theorem affineTerm_identity (x p : Point) (i : Fin D.m) :
    D.affineTerm x i p = sqDist p x - sqNorm x - sqDist p (D.center i) := by
  dsimp [affineTerm, dot, vsub, sqNorm, sqDist]
  ring

theorem affineTerm_le_envelope (x p : Point) (i : Fin D.m) :
    D.affineTerm x i p ≤ D.affineEnvelope x p :=
  Finset.le_sup' (fun j => D.affineTerm x j p) (Finset.mem_univ i)

theorem affineEnvelope_attained (x p : Point) :
    ∃ i, D.affineEnvelope x p = D.affineTerm x i p := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' D.labels_nonempty
    (fun i => D.affineTerm x i p)
  exact ⟨i, hi⟩

theorem affineEnvelope_continuous (x : Point) : Continuous (D.affineEnvelope x) :=
  Continuous.finset_sup'_apply D.labels_nonempty
    (by intro i _; fun_prop [affineTerm, dot, vsub, sqNorm])

theorem affineTerm_eq_iff_cell (x : Point) {p : Point} (hp : inUnitDisk p)
    (i : Fin D.m) :
    D.affineTerm x i p = D.affineEnvelope x p ↔ VoronoiCell D.center i p := by
  constructor
  · intro he
    refine ⟨hp, ?_⟩
    intro j
    have hj := D.affineTerm_le_envelope x p j
    rw [← he, D.affineTerm_identity, D.affineTerm_identity] at hj
    linarith
  · intro hi
    apply le_antisymm (D.affineTerm_le_envelope x p i)
    obtain ⟨j, hj⟩ := D.affineEnvelope_attained x p
    rw [hj, D.affineTerm_identity, D.affineTerm_identity]
    linarith [hi.2 j]

def activeCenters (p : Point) : Set Point :=
  D.center '' {i | VoronoiCell D.center i p}

/-- The affine envelope has an interior minimizer whenever the target point
is more than the covering radius from the boundary of the unit disk. -/
theorem affineEnvelope_interior_minimum (x : Point)
    (hx : length x + D.rho < 1) :
    ∃ p : Point, sqNorm p < 1 ∧
      ∀ q, inUnitDisk q → D.affineEnvelope x p ≤ D.affineEnvelope x q := by
  have hxlen : length x < 1 := by linarith [D.radius_nonneg]
  have hxUnit : inUnitDisk x := by
    apply (unitDisk_iff x).mpr
    nlinarith [length_sq x, length_nonneg x]
  obtain ⟨p, hp, hmin⟩ := unit_disk_compact.exists_isMinOn ⟨x, hxUnit⟩
    (D.affineEnvelope_continuous x).continuousOn
  have hmin' : ∀ q, inUnitDisk q → D.affineEnvelope x p ≤ D.affineEnvelope x q :=
    isMinOn_iff.mp hmin
  have hxx : D.affineEnvelope x x ≤ -sqNorm x := by
    apply Finset.sup'_le D.labels_nonempty
    intro i _
    rw [D.affineTerm_identity]
    have hn : 0 ≤ sqDist x (D.center i) := sqNorm_nonneg (vsub x (D.center i))
    simp only [sqDist, sub_self] at *
    linarith
  have hpUpper : D.affineEnvelope x p ≤ -sqNorm x := (hmin' x hxUnit).trans hxx
  refine ⟨p, ?_, hmin'⟩
  have hpLe : sqNorm p ≤ 1 := (unitDisk_iff p).mp hp
  by_contra! hnot
  have hpEq : sqNorm p = 1 := le_antisymm hpLe hnot
  have hpLen : length p = 1 := by nlinarith [length_sq p, length_nonneg p]
  have ht := length_vsub_triangle p x (0, 0)
  rw [length_vsub_zero, length_vsub_zero, hpLen] at ht
  have hfar : D.rho < length (vsub p x) := by linarith
  have hsq : D.rho ^ 2 < sqDist p x := by
    have hh : length (vsub p x) ^ 2 = sqDist p x := length_sq _
    nlinarith [D.radius_nonneg]
  obtain ⟨i, hi⟩ := D.covering.2 p hp
  have hle := D.affineTerm_le_envelope x p i
  rw [D.affineTerm_identity] at hle
  linarith

/-- The target lies in the convex hull of the genuine nearest-site set at
some point of the disk.  This is the finite affine-envelope carrier theorem.
-/
theorem affine_active_carrier (x : Point) (hx : length x + D.rho < 1) :
    ∃ p : Point, sqNorm p < 1 ∧ x ∈ convexHull ℝ (D.activeCenters p) := by
  classical
  obtain ⟨p, hp, hmin⟩ := D.affineEnvelope_interior_minimum x hx
  have hpUnit := (unitDisk_iff p).mpr hp.le
  refine ⟨p, hp, ?_⟩
  by_contra hout
  have hfin : (D.activeCenters p).Finite :=
    (Set.toFinite {i : Fin D.m | VoronoiCell D.center i p}).image D.center
  have hne : (D.activeCenters p).Nonempty := by
    obtain ⟨i, hi⟩ := D.affineEnvelope_attained x p
    exact ⟨D.center i, i, (D.affineTerm_eq_iff_cell x hpUnit i).mp hi.symm, rfl⟩
  obtain ⟨v, hv, hsep⟩ := finite_hull_strict_separation hfin hne hout
  let path : ℝ → Point := fun t => vsub p (vsmul t v)
  have path_zero : path 0 = p := by apply Prod.ext <;> simp [path, vsub, vsmul]
  have hpath : Continuous path := by
    dsimp [path, vsub, vsmul]
    fun_prop
  have hpathNorm : Continuous (fun t : ℝ => sqNorm (path t)) :=
    (by fun_prop [sqNorm] : Continuous (fun q : Point => sqNorm q)).comp hpath
  have hpathTerm (i : Fin D.m) : Continuous (fun t : ℝ => D.affineTerm x i (path t)) :=
    (by fun_prop [affineTerm, dot, vsub, sqNorm] :
      Continuous (fun q : Point => D.affineTerm x i q)).comp hpath
  let U : Set ℝ := {t | sqNorm (path t) < 1} ∩
    ⋂ i : Fin D.m, if D.affineTerm x i p = D.affineEnvelope x p then Set.univ
      else {t | D.affineTerm x i (path t) < D.affineEnvelope x p}
  have hU : IsOpen U := by
    apply IsOpen.inter (isOpen_lt hpathNorm continuous_const)
    apply isOpen_iInter_of_finite
    intro i
    by_cases hi : D.affineTerm x i p = D.affineEnvelope x p
    · simp [hi]
    · simp only [hi, ite_false]
      exact isOpen_lt (hpathTerm i) continuous_const
  have hzero : (0 : ℝ) ∈ U := by
    constructor
    · simpa only [Set.mem_ofPred_eq, path_zero] using hp
    · apply Set.mem_iInter.mpr
      intro i
      by_cases hi : D.affineTerm x i p = D.affineEnvelope x p
      · simp [hi]
      · simp only [hi, ite_false, Set.mem_ofPred_eq, path_zero]
        exact lt_of_le_of_ne (D.affineTerm_le_envelope x p i) hi
  obtain ⟨t, ht, _, htU⟩ := CircleArcConvexity.exists_right_mem_open hU hzero
    (by norm_num : (0 : ℝ) < 1)
  have hdecrease : ∀ i, D.affineTerm x i (path t) < D.affineEnvelope x p := by
    intro i
    by_cases hi : D.affineTerm x i p = D.affineEnvelope x p
    · have hci : D.center i ∈ D.activeCenters p :=
        ⟨i, (D.affineTerm_eq_iff_cell x hpUnit i).mp hi, rfl⟩
      have hd : 0 < dot v (vsub (D.center i) x) := hv.trans_le (hsep _ hci)
      have hpos : 0 < 2 * t * dot v (vsub (D.center i) x) := by positivity
      have hid : D.affineTerm x i (path t) = D.affineTerm x i p -
          2 * t * dot v (vsub (D.center i) x) := by
        dsimp [affineTerm, path, dot, vsub, vsmul, sqNorm]
        ring
      rw [hid, hi]
      linarith
    · have h := Set.mem_iInter.mp htU.2 i
      simpa only [hi, ite_false, Set.mem_ofPred_eq] using h
  have hstrict : D.affineEnvelope x (path t) < D.affineEnvelope x p :=
    (Finset.sup'_lt_iff D.labels_nonempty).mpr (fun i _ => hdecrease i)
  exact not_lt_of_ge (hmin (path t) ((unitDisk_iff _).mpr htU.1.le)) hstrict

def faceCarrier (f : D.Face) : Set Point :=
  convexHull ℝ (D.center '' (↑f.val : Set (Fin D.m)))

/-- All convex combinations of an actual face retain its single physical
common-radius disk; this is stronger than separate rod statements. -/
theorem faceCarrier_in_witness_disk (f : D.Face) :
    D.faceCarrier f ⊆ StarBoundaryCover.disk (D.witness f) D.rho := by
  apply convexHull_min _ (StarBoundaryCover.disk_convex _ _)
  rintro _ ⟨i, hi, rfl⟩
  have h := D.witness_rods f hi
  change sqDist (D.center i) (D.witness f) ≤ D.rho ^ 2
  have he : sqDist (D.center i) (D.witness f) = sqDist (D.witness f) (D.center i) := by
    dsimp [sqDist]
    ring
  rwa [he]

private theorem active_center_interior {x p : Point}
    (_hp : inUnitDisk p) (hx : x ∈ convexHull ℝ (D.activeCenters p))
    (hsmall : length x + 3 * D.rho < 1) :
    ∀ i, VoronoiCell D.center i p → i ∉ D.boundaryOwners := by
  have hsub : convexHull ℝ (D.activeCenters p) ⊆
      StarBoundaryCover.disk p D.rho := by
    apply convexHull_min _ (StarBoundaryCover.disk_convex _ _)
    rintro _ ⟨i, hi, rfl⟩
    have h := cell_distance_le D.covering hi
    change sqDist (D.center i) p ≤ D.rho ^ 2
    have he : sqDist (D.center i) p = sqDist p (D.center i) := by dsimp [sqDist]; ring
    rwa [he]
  have hxp : length (vsub x p) ≤ D.rho :=
    length_le_radius_of_sqDist_le D.radius_nonneg (hsub hx)
  have hpx := length_vsub_triangle p x (0, 0)
  rw [length_vsub_zero, length_vsub_zero, length_vsub_swap p x] at hpx
  intro i hi hOwner
  have hci : length (vsub p (D.center i)) ≤ D.rho :=
    length_le_radius_of_sqDist_le D.radius_nonneg (cell_distance_le D.covering hi)
  have htriangle := length_vsub_triangle (D.center i) p (0, 0)
  rw [length_vsub_zero, length_vsub_zero, length_vsub_swap (D.center i) p] at htriangle
  have hfar := boundary_center_far D.covering hOwner
  linarith

/-- Extend the nearest carrier to a face.  The singleton and pair cases
use genuine interior-cell/edge incidence, preserving all active labels. -/
theorem actual_face_carrier (x : Point) (hsmall : length x + 3 * D.rho < 1) :
    ∃ f : D.Face, x ∈ D.faceCarrier f := by
  classical
  obtain ⟨p, hp, hx⟩ := D.affine_active_carrier x (by linarith [D.radius_nonneg])
  have hpUnit := (unitDisk_iff p).mpr hp.le
  have hiInner := D.active_center_interior hpUnit hx hsmall
  let : NeZero D.m := ⟨ne_of_gt D.positive⟩
  obtain ⟨i, hi⟩ := closest_cell_exists D.center p hpUnit
  have extend : ∃ f : D.Face, ∀ l, VoronoiCell D.center l p → l ∈ f.val := by
    by_cases hjExists : ∃ j, j ≠ i ∧ VoronoiCell D.center j p
    · obtain ⟨j, hji, hj⟩ := hjExists
      by_cases hkExists : ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell D.center k p
      · obtain ⟨k, hki, hkj, hk⟩ := hkExists
        obtain ⟨f, _, hfp⟩ := D.triple_tie_exhaustive hji.symm hkj.symm hki.symm hi hj hk
        refine ⟨f, ?_⟩
        intro l hl
        apply (D.witness_owners_iff f l).mp
        rwa [hfp]
      · obtain ⟨f, hif, hjf⟩ := InteriorVoronoiDegree.neighbor_has_face
          D.normalizedCover (hiInner i hi)
          (InteriorVoronoiDegree.mem_neighbors.mpr ⟨hji.symm, p, hi, hj⟩)
        refine ⟨f, ?_⟩
        intro l hl
        by_cases hli : l = i
        · simpa only [hli] using hif
        by_cases hlj : l = j
        · simpa only [hlj] using hjf
        exact (hkExists ⟨l, hli, hlj, hl⟩).elim
    · obtain ⟨j, hj⟩ := InteriorVoronoiDegree.neighbors_nonempty
        D.prepared.private_points i (hiInner i hi)
      obtain ⟨f, hif, _⟩ := InteriorVoronoiDegree.neighbor_has_face
        D.normalizedCover (hiInner i hi) hj
      refine ⟨f, ?_⟩
      intro l hl
      by_cases hli : l = i
      · simpa only [hli] using hif
      exact (hjExists ⟨l, hli, hl⟩).elim
  obtain ⟨f, hf⟩ := extend
  refine ⟨f, ?_⟩
  apply (convexHull_mono ?_) hx
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, hf l hl, rfl⟩

/-- Every actual face carrying a sufficiently central point is all-interior.
Its own circumcenter supplies the two radius bounds used here. -/
theorem faceCarrier_is_III {x : Point} (hsmall : length x + 3 * D.rho < 1)
    (f : D.Face) (hx : x ∈ D.faceCarrier f) : f ∈ D.IIIfaces := by
  apply (D.mem_IIIfaces f).mpr
  have hxp : length (vsub x (D.witness f)) ≤ D.rho :=
    length_le_radius_of_sqDist_le D.radius_nonneg (D.faceCarrier_in_witness_disk f hx)
  intro i hi hOwner
  have hci := D.witness_rod_length f hi
  have hcx := length_vsub_triangle (D.center i) (D.witness f) x
  rw [length_vsub_swap (D.center i) (D.witness f),
    length_vsub_swap (D.witness f) x] at hcx
  have hco := length_vsub_triangle (D.center i) x (0, 0)
  rw [length_vsub_zero, length_vsub_zero] at hco
  have hfar := boundary_center_far D.covering hOwner
  linarith

def coreRadius : ℝ := (1 - 3 * D.rho) / 2

include hthird in
theorem coreRadius_pos_of_third : 0 < D.coreRadius := by
  dsimp [coreRadius]
  linarith [hthird]

include hthird in
/-- A positive-radius closed disk belongs to the union of actual III faces.
No assumption that the origin avoids sites or shared edges is needed. -/
theorem core_carrier_of_third (x : Point) (hx : length x ≤ D.coreRadius) :
    ∃ f : D.Face, f ∈ D.IIIfaces ∧ x ∈ D.faceCarrier f := by
  have hs : length x + 3 * D.rho < 1 := by
    dsimp [coreRadius] at hx
    linarith [hthird]
  obtain ⟨f, hf⟩ := D.actual_face_carrier x hs
  exact ⟨f, D.faceCarrier_is_III hs f hf, hf⟩

include hthird in
theorem IIIfaces_nonempty_of_third : D.IIIfaces.Nonempty := by
  have hzero : length (0, 0) ≤ D.coreRadius := by
    simpa [length, sqNorm] using (D.coreRadius_pos_of_third hthird).le
  obtain ⟨f, hf, _⟩ := D.core_carrier_of_third hthird (0, 0) hzero
  exact ⟨f, hf⟩

include hthird in
/-- A simple actual III/IIO supported cycle exists with no additional geometric premises.
Location of this selected cycle relative to the origin is still separate.
-/
theorem actual_supported_cycle_exists_of_third : Nonempty D.ActualSupportedCycle :=
  D.supported_cycle_of_III_nonempty (D.IIIfaces_nonempty_of_third hthird)

end RadialStrictVoronoiCover

end
end DiskCovering
