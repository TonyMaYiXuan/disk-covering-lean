module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Geometry.GraphTopology
public import DiskCovering.N30.Lower.Geometry.FixedScaleBridge
public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Exact.CoordinateMVT
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea

@[expose] public section

/-!
Continuous scaled-geometry to M2 K2-oracle bridge directly on any
`D: RadialStrictVoronoiCover n R` with `D.rho < upperRadius` (in particular
any strict 30-disk competitor `D: RadialStrictVoronoiCover 30 radius`), scaled
via `FixedScaleBridge.scaleFactor D.rho` to the fixed scale `U_30 = upperRadius`
(`Q_0 = 1 / upperRadius`):

1. **Boundary Edge Physical-to-Oracle (`C_ij`, `D_cut`, `C_e2`, `C_leaf`)**:
   - Exact equivalence `betaOfS Q0 (scaledNormRadius D i) = scaledFootprintHalfAngle D i`,
     `sqDist p q / U² = chordSq`, `angle (0 - p) (q - p) = geomEtaI`, and Law-of-Cosines
     angular cap `chordSq ≤ lMaxSq ↔ δ ≤ deltaLen`.
   - Exact polar-angle additivity along 1-, 2-, and 3-step boundary chains (`r ∈ {1, 2, 3}`),
     proving `BoundaryOracle.BoundaryDomain` for ordinary edges (`C_ij`), 1-skip cuts
     (`D_cut`), 2-skip quads (`C_e2`), and virtual leaf chords (`C_leaf`).
   - Exact identity `physicalBoundaryWeight = BoundaryOracle.boundaryObj` and unconditional
     certification transfer from `checkBoundaryTree` / `autoCheckBoundary`.
2. **Delaunay Face Physical-to-Oracle (`H_f` / `A_ij`)**:
   - Inscribed-triangle circumradius `ρ_f = r'_f / U ∈ [0, 1)`, Law of Sines edge
     identities, exact area identity `scaledFaceArea D f / U² = 2 ρ_f² ∏ sin θ_k`,
     exact identity `physicalTriangleWeight = FaceAndRadialOracle.faceObj` (plus angle
     gauge shift `m_k (2 θ_k - π)`), sorting invariance (`θ_0 ≤ θ_1 ≤ θ_2`) for symmetric
     `FaceSpec`, and unconditional transfer from `checkFaceTree` / `autoCheckFace`.
3. **Virtual Leaf Triangle (`T_pad`, CCW & CW) & Eq. (8) Physical-to-Oracle**:
   - Exact Law-of-Cosines `PadDomain` and exact orientation-intrinsic match to
     `FaceAndRadialOracle.padObj` in both CCW and CW orientations, exact degree-4 leaf
     shoelace/angle replacement identity, and exact `sin²(δ / 2)` chord-distance transfer
     from `CoordinateMVT.checkEq8Interval`.
4. **Pointwise Boundary-Owner Angle Conservation & Global Telescoping Identity**:
   - Exact pointwise owner angle conservation `∑_{f ∋ O_k} θ_f(O_k) = η_L^{(k)} + η_R^{(k-1)}`,
     exact global telescoping sum `∑_f dualFaceWeight + ∑_k dualBoundaryWeight`,
     subfamily excision conservation (`actualDirectedBoundary S`), and the unconditional
     global K2-certified refutation principle (`False` from strictly negative certified sum).
-/

namespace DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge

open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one Q0_gt_four
   rho_lt_upperRadius)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff site_decomposition face_count_euler)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaleFactor scaleFactor_pos_lt_one scaledCenter scaledWitness scaledNormRadius
   footprintHalfAngle scaledFootprintHalfAngle polarGap scaledPolarGap
   length_smul_of_pos sqDist_smul cross_smul angle_smul_of_pos signedValue_smul_of_pos
   owner_length_pos owner_abs_sub_one_le scaled_owner_length_pos scaled_owner_abs_sub_one_le
   lemma_B1_radial_band lemma_B1_face_circumradius lemma_B3_scaled lemma_B4_ccw_order
   scaledFaceArea scaledSectorArea scaledSectorArea_eq_half_cross scaledSectorArea_normalized
   lemma_B5_area_telescoping starAngleLeft starAngleRight lemma_B5_sector_angle_sum
   lemma_B5_total_star_angle_sum lemma_B5_subfamily_telescoping lemma_B6_potential_telescoping)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.CoordinateMVT
  (Box1 Box2 Box3 BoxTree sinHalfSq sinHalfSq_eq checkEq8Interval checkEq8Interval_sound)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS alphaMax xMax sOfX betaOfX exists_x_of_s
   chordSq halfChord dxI dxJ geomEtaI chordSq_eq_cos dxI_eq_cos dxJ_eq_cos
   checkBoundaryTree checkBoundaryTree_sound autoCheckBoundary autoCheckBoundary_sound
   sampleCijSpecU30 sampleCijSpecU30_certified)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj faceLinC faceQuadA faceQuadB
   checkFaceTree checkFaceTree_sound autoCheckFace autoCheckFace_sound
   pureAreaFaceSpec pureAreaFaceSpec_certified
   PadSpec PadDomain padObj checkPadTree checkPadTree_sound autoCheckPad autoCheckPad_sound)
open DiskCovering.N30.Lower.Classification (diagram_faces)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic
  (cross dot length length_nonneg length_sq length_vsub_swap sqDist_eq sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Basic.VectorAngle
open DiskCovering.Geometry.Basic.SignedAngle
open DiskCovering.Geometry.Basic.TriangleChordAngles (triangle_angle_sum actual_sine)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (outerEdges outer_edge_face full_boundary_eq_outer)
open DiskCovering.Geometry.Wheel.PolarChordDistance (polarPoint)
open DiskCovering.Energy.SupportCapacity.UnitCircleFootprint
  (cosine halfAngle share direction direction_unit physical pi_share)
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Scale Constants, Law of Cosines, & Scaled Two-Point Geometry -/

/-- A `BoundarySpec` matches the certified fixed scale `Q_0 = 1 / upperRadius`. -/
def AtScaleU30 (sp : BoundarySpec) : Prop :=
  (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0

theorem Q0_eq_u30_frac : Q0 = (1000000000 : ℝ) / 218039432 := by
  unfold Q0 upperRadius upperRadiusQ
  norm_num

theorem Q0_gt_one : (1 : ℝ) < Q0 := by
  linarith [Q0_gt_four]

theorem Q0_pos : (0 : ℝ) < Q0 := by
  linarith [Q0_gt_one]

theorem inv_Q0_eq_upperRadius : 1 / Q0 = upperRadius := by
  unfold Q0
  rw [one_div_one_div]

theorem alphaMax_Q0_eq : alphaMax Q0 = Real.arcsin upperRadius := by
  unfold alphaMax
  rw [inv_Q0_eq_upperRadius]

theorem alphaMax_Q0_nonneg : 0 ≤ alphaMax Q0 := by
  rw [alphaMax_Q0_eq]
  simpa [Real.arcsin_zero] using Real.arcsin_le_arcsin upperRadius_pos.le

theorem alphaMax_Q0_lt_pi_div_six : alphaMax Q0 < Real.pi / 6 := by
  rw [alphaMax_Q0_eq]
  have hlt : upperRadius < Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six]
    linarith [upperRadius_lt_quarter]
  have h := Real.arcsin_lt_arcsin (by linarith [upperRadius_pos]) hlt (Real.sin_le_one _)
  rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h

theorem six_mul_alphaMax_Q0_lt_pi : 6 * alphaMax Q0 < Real.pi := by
  linarith [alphaMax_Q0_lt_pi_div_six]

/-- Exact equivalence between `BoundaryOracle.betaOfS Q0` and
`UnitCircleFootprint.halfAngle upperRadius`. -/
theorem betaOfS_eq_halfAngle {p : Point} (hp : 0 < length p) :
    betaOfS Q0 (length p / upperRadius) = halfAngle upperRadius p := by
  have hu : 0 < upperRadius := upperRadius_pos
  unfold betaOfS halfAngle cosine Q0
  congr 1
  field_simp [hu.ne', hp.ne']

theorem betaOfS_scaledNormRadius {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    betaOfS Q0 (scaledNormRadius D (D.boundary.owner k)) =
      scaledFootprintHalfAngle D (D.boundary.owner k) :=
  betaOfS_eq_halfAngle (scaled_owner_length_pos D hU k)

theorem scaledFootprintHalfAngle_mem {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    0 ≤ scaledFootprintHalfAngle D (D.boundary.owner k) ∧
    scaledFootprintHalfAngle D (D.boundary.owner k) ≤ alphaMax Q0 := by
  have hphys := physical upperRadius_pos.le upperRadius_lt_one
    (scaled_owner_length_pos D hU k) (scaled_owner_abs_sub_one_le D hU k)
  rcases hphys with ⟨hlo, hhi⟩
  have hpi := pi_share upperRadius (scaledCenter D (D.boundary.owner k))
  have hmul_lo : 0 ≤ Real.pi * share upperRadius (scaledCenter D (D.boundary.owner k)) :=
    mul_nonneg Real.pi_pos.le hlo
  have hmul_hi : Real.pi * share upperRadius (scaledCenter D (D.boundary.owner k)) ≤
      Real.arcsin upperRadius := by
    have hhi' : share upperRadius (scaledCenter D (D.boundary.owner k)) ≤
        Real.arcsin upperRadius / Real.pi := hhi
    have h1 := mul_le_mul_of_nonneg_left hhi' Real.pi_pos.le
    have h2 : Real.pi * (Real.arcsin upperRadius / Real.pi) = Real.arcsin upperRadius :=
      mul_div_cancel₀ _ Real.pi_ne_zero
    linarith
  rw [hpi] at hmul_lo hmul_hi
  rw [alphaMax_Q0_eq]
  exact ⟨hmul_lo, hmul_hi⟩

/-- Explicit smooth angle coordinates `(x_i, x_j) ∈ [0, xMax Q0]²` realizing any two scaled
boundary owners of `D` in `BoundaryOracle`'s singularity-free 3D box coordinates. -/
theorem exists_smooth_angle_coords {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k1 k2 : Fin D.B) :
    ∃ xi xj : ℝ,
      xi ∈ Set.Icc (0 : ℝ) (xMax Q0) ∧
      xj ∈ Set.Icc (0 : ℝ) (xMax Q0) ∧
      sOfX Q0 xi = scaledNormRadius D (D.boundary.owner k1) ∧
      betaOfX Q0 xi = scaledFootprintHalfAngle D (D.boundary.owner k1) ∧
      sOfX Q0 xj = scaledNormRadius D (D.boundary.owner k2) ∧
      betaOfX Q0 xj = scaledFootprintHalfAngle D (D.boundary.owner k2) := by
  have hb1 := lemma_B1_radial_band D hU k1
  have hb2 := lemma_B1_radial_band D hU k2
  obtain ⟨xi, hxi, hsi, hbi⟩ := exists_x_of_s Q0_gt_one hb1.1.le hb1.2.le
  obtain ⟨xj, hxj, hsj, hbj⟩ := exists_x_of_s Q0_gt_one hb2.1.le hb2.2.le
  rw [betaOfS_scaledNormRadius D hU k1] at hbi
  rw [betaOfS_scaledNormRadius D hU k2] at hbj
  exact ⟨xi, xj, hxi, hxj, hsi, hbi, hsj, hbj⟩

/-- Exact normalized squared chord distance `|p - q|² / U² = chordSq s_p s_q (angle p q)`. -/
theorem sqDist_div_U_sq_eq_chordSq (p q : Point) :
    sqDist p q / upperRadius ^ 2 =
      chordSq (length p / upperRadius) (length q / upperRadius) (angle p q) := by
  have hu : 0 < upperRadius := upperRadius_pos
  rw [chordSq_eq_cos, sqDist_eq, ← length_sq p, ← length_sq q, gram p q]
  field_simp [hu.ne']

/-- Exact normalized half-chord length `|q - p| / (2 U) = halfChord s_p s_q (angle p q)`. -/
theorem length_vsub_div_two_U_eq_halfChord (p q : Point) :
    length (vsub q p) / (2 * upperRadius) =
      halfChord (length p / upperRadius) (length q / upperRadius) (angle p q) := by
  have hu : 0 < upperRadius := upperRadius_pos
  have hsq : sqNorm (vsub q p) = sqDist p q := by dsimp [sqNorm, vsub, sqDist]; ring
  unfold halfChord
  rw [← sqDist_div_U_sq_eq_chordSq p q]
  unfold length
  rw [hsq]
  have hid : sqDist p q / upperRadius ^ 2 / 4 = sqDist p q / (2 * upperRadius) ^ 2 := by ring
  rw [hid, Real.sqrt_div (by dsimp [sqDist]; positivity), Real.sqrt_sq (by positivity)]

/-- Exact Law-of-Cosines formula for the base angle `η_i = ∠((0 - p), (q - p))`. -/
theorem star_angle_left_eq_geomEtaI {p q : Point}
    (hp : 0 < length p) (hpq : 0 < sqDist p q) :
    angle (vsub (0, 0) p) (vsub q p) =
      geomEtaI (length p / upperRadius) (length q / upperRadius) (angle p q) := by
  have hu : 0 < upperRadius := upperRadius_pos
  have hlen0 : length (vsub (0, 0) p) = length p := by
    unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hlen_qp : length (vsub q p) =
      upperRadius * Real.sqrt (chordSq (length p / upperRadius) (length q / upperRadius) (angle p q)) := by
    have h := length_vsub_div_two_U_eq_halfChord p q
    unfold halfChord at h
    have hch : 0 ≤ chordSq (length p / upperRadius) (length q / upperRadius) (angle p q) := by
      rw [← sqDist_div_U_sq_eq_chordSq]; exact div_nonneg (by dsimp [sqDist]; positivity) (sq_nonneg _)
    have h4 : Real.sqrt (chordSq (length p / upperRadius) (length q / upperRadius) (angle p q) / 4) =
        Real.sqrt (chordSq (length p / upperRadius) (length q / upperRadius) (angle p q)) / 2 := by
      rw [Real.sqrt_div hch, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4] at h
    have h2u : (2 * upperRadius : ℝ) ≠ 0 := by positivity
    have hmul := (div_eq_iff h2u).mp h
    linarith
  have hdot : dot (vsub (0, 0) p) (vsub q p) =
      length p * (length p - length q * Real.cos (angle p q)) := by
    have h1 : dot (vsub (0, 0) p) (vsub q p) = sqNorm p - dot p q := by
      dsimp [dot, vsub, sqNorm]; ring
    rw [h1, ← length_sq p, gram p q]; ring
  have hch_pos : 0 < chordSq (length p / upperRadius) (length q / upperRadius) (angle p q) := by
    rw [← sqDist_div_U_sq_eq_chordSq]; exact div_pos hpq (sq_pos_of_pos hu)
  have hr_pos : 0 < Real.sqrt (chordSq (length p / upperRadius) (length q / upperRadius) (angle p q)) :=
    Real.sqrt_pos.mpr hch_pos
  unfold geomEtaI
  change Real.arccos (dot (vsub (0, 0) p) (vsub q p) /
    (length (vsub (0, 0) p) * length (vsub q p))) = _
  rw [hlen0, hlen_qp, hdot, dxI_eq_cos]
  congr 1
  field_simp [hp.ne', hu.ne', hr_pos.ne']

/-- Exact star-triangle angle sum `angle p q + η_i + η_j = π` for ALL pairs of distinct
nonzero planar points `(p, q)` (including collinear cut-chords `cross p q = 0`). -/
theorem star_angle_sum_eq_pi {p q : Point}
    (hp : 0 < length p) (hq : 0 < length q) (hpq : 0 < sqDist p q) :
    angle p q + angle (vsub (0, 0) p) (vsub q p) + angle (vsub p q) (vsub (0, 0) q) = Real.pi := by
  by_cases hcr : cross p q ≠ 0
  · have hne : cross (vsub p (0, 0)) (vsub q (0, 0)) ≠ 0 := by
      have hv1 : vsub p (0, 0) = p := by ext <;> simp [vsub]
      have hv2 : vsub q (0, 0) = q := by ext <;> simp [vsub]
      rwa [hv1, hv2]
    have htri := triangle_angle_sum hne
    have hv1 : vsub p (0, 0) = p := by ext <;> simp [vsub]
    have hv2 : vsub q (0, 0) = q := by ext <;> simp [vsub]
    rw [hv1, hv2, angle_symm (vsub q p) (vsub (0, 0) p),
      angle_symm (vsub (0, 0) q) (vsub p q)] at htri
    exact htri
  · push Not at hcr
    have hsin : Real.sin (angle p q) = 0 := by
      have h := cross_eq_of_nonneg (u := p) (v := q) (le_of_eq hcr.symm)
      rw [hcr] at h
      have hmul : length p * length q ≠ 0 := (mul_pos hp hq).ne'
      exact (mul_eq_zero.mp h.symm).resolve_left hmul
    have hcos_sq : Real.cos (angle p q) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (angle p q)
      rw [hsin] at this; linarith
    have hsq_swap : 0 < sqDist q p := by rw [sqDist_swap]; exact hpq
    have hetaI := star_angle_left_eq_geomEtaI hp hpq
    have hetaJ : angle (vsub p q) (vsub (0, 0) q) =
        geomEtaI (length q / upperRadius) (length p / upperRadius) (angle p q) := by
      rw [angle_symm, star_angle_left_eq_geomEtaI hq hsq_swap, angle_symm]
    rw [hetaI, hetaJ]
    set sp := length p / upperRadius
    set sq := length q / upperRadius
    have hsp : 0 < sp := div_pos hp upperRadius_pos
    have hsq' : 0 < sq := div_pos hq upperRadius_pos
    rcases sq_eq_one_iff.mp hcos_sq with hcos1 | hcosM1
    · have hd0 : angle p q = 0 := by
        have h := congrArg Real.arccos hcos1
        rw [Real.arccos_cos (angle_mem_Icc p q).1 (angle_mem_Icc p q).2, Real.arccos_one] at h
        exact h
      rw [hd0]
      unfold geomEtaI
      rw [dxI_eq_cos, dxI_eq_cos, chordSq_eq_cos, chordSq_eq_cos, Real.cos_zero]
      have hch1 : sp ^ 2 + sq ^ 2 - 2 * sp * sq * 1 = (sp - sq) ^ 2 := by ring
      have hch2 : sq ^ 2 + sp ^ 2 - 2 * sq * sp * 1 = (sp - sq) ^ 2 := by ring
      rw [hch1, hch2, Real.sqrt_sq_eq_abs]
      have hne_s : sp ≠ sq := by
        intro heq
        have h0 : sqDist p q / upperRadius ^ 2 = 0 := by
          rw [sqDist_div_U_sq_eq_chordSq, hd0, chordSq_eq_cos, Real.cos_zero]
          change sp ^ 2 + sq ^ 2 - 2 * sp * sq * 1 = 0
          rw [heq]; ring
        have hpos : 0 < sqDist p q / upperRadius ^ 2 := div_pos hpq (sq_pos_of_pos upperRadius_pos)
        linarith
      rcases lt_or_gt_of_ne hne_s with hlt | hgt
      · have habs : |sp - sq| = sq - sp := by rw [abs_of_neg (by linarith)]; ring
        have hpos : 0 < sq - sp := by linarith
        rw [habs, show (sp - sq * 1) / (sq - sp) = -1 by field_simp [hpos.ne']; ring,
          show (sq - sp * 1) / (sq - sp) = 1 by field_simp [hpos.ne'],
          Real.arccos_neg_one, Real.arccos_one]
        ring
      · have habs : |sp - sq| = sp - sq := abs_of_pos (by linarith)
        have hpos : 0 < sp - sq := by linarith
        rw [habs, show (sp - sq * 1) / (sp - sq) = 1 by field_simp [hpos.ne'],
          show (sq - sp * 1) / (sp - sq) = -1 by field_simp [hpos.ne']; ring,
          Real.arccos_one, Real.arccos_neg_one]
        ring
    · have hdpi : angle p q = Real.pi := by
        have h := congrArg Real.arccos hcosM1
        rw [Real.arccos_cos (angle_mem_Icc p q).1 (angle_mem_Icc p q).2, Real.arccos_neg_one] at h
        exact h
      rw [hdpi]
      unfold geomEtaI
      rw [dxI_eq_cos, dxI_eq_cos, chordSq_eq_cos, chordSq_eq_cos, Real.cos_pi]
      have hch1 : sp ^ 2 + sq ^ 2 - 2 * sp * sq * (-1) = (sp + sq) ^ 2 := by ring
      have hch2 : sq ^ 2 + sp ^ 2 - 2 * sq * sp * (-1) = (sp + sq) ^ 2 := by ring
      have hsum_pos : 0 < sp + sq := by linarith
      rw [hch1, hch2, Real.sqrt_sq hsum_pos.le,
        show (sp - sq * (-1)) / (sp + sq) = 1 by field_simp [hsum_pos.ne']; ring,
        show (sq - sp * (-1)) / (sp + sq) = 1 by field_simp [hsum_pos.ne']; ring,
        Real.arccos_one]
      ring

/-- Law-of-Cosines maximum angular separation `δ_len(s_i, s_j, lMaxSq)` for normalized chord
squared-length bound `chordSq s_i s_j δ ≤ lMaxSq`. -/
def deltaLen (si sj lMaxSq : ℝ) : ℝ :=
  Real.arccos (max (-1) (min 1 ((si ^ 2 + sj ^ 2 - lMaxSq) / (2 * si * sj))))

/-- Exact Law-of-Cosines equivalence `chordSq si sj d ≤ lMaxSq ↔ d ≤ deltaLen si sj lMaxSq`. -/
theorem chordSq_le_iff_le_deltaLen {si sj d lMaxSq : ℝ}
    (hsi : 0 < si) (hsj : 0 < sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hdiff : (si - sj) ^ 2 ≤ lMaxSq) :
    chordSq si sj d ≤ lMaxSq ↔ d ≤ deltaLen si sj lMaxSq := by
  have hden : 0 < 2 * si * sj := by positivity
  set q : ℝ := (si ^ 2 + sj ^ 2 - lMaxSq) / (2 * si * sj)
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one hden]
    nlinarith
  have hmin : min 1 q = q := min_eq_right hq_le1
  have hq_mem : max (-1) (min 1 q) ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [hmin]
    exact ⟨le_max_left _ _, max_le (by norm_num) hq_le1⟩
  have hcos_eq : Real.cos (deltaLen si sj lMaxSq) = max (-1) q := by
    unfold deltaLen
    rw [Real.cos_arccos hq_mem.1 hq_mem.2, hmin]
  have hcd_ge_m1 : -1 ≤ Real.cos d := Real.neg_one_le_cos d
  have hch_iff : chordSq si sj d ≤ lMaxSq ↔ q ≤ Real.cos d := by
    rw [chordSq_eq_cos]
    dsimp [q]
    rw [div_le_iff₀ hden]
    constructor <;> intro h <;> linarith
  rw [hch_iff]
  constructor
  · intro hq_le
    have hmax_le : max (-1) q ≤ Real.cos d := max_le hcd_ge_m1 hq_le
    have h := Real.arccos_le_arccos hmax_le
    rw [Real.arccos_cos hd0 hd1, ← hmin] at h
    exact h
  · intro hd_le
    have hcos : Real.cos (deltaLen si sj lMaxSq) ≤ Real.cos d :=
      Real.antitoneOn_cos ⟨hd0, hd1⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hd_le
    rw [hcos_eq] at hcos
    exact (le_max_right (-1) q).trans hcos

/-! ### Scaled Voronoi Edge-Length Bounds -/

theorem voronoiAdjacent_sqDist_le {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {a b : Fin D.m} (hab : VoronoiAdjacent D.center a b) :
    sqDist (D.center a) (D.center b) ≤ 4 * D.rho ^ 2 := by
  obtain ⟨_, w, hwa, hwb⟩ := hab
  have ha : sqDist w (D.center a) ≤ D.rho ^ 2 := cell_distance_le D.covering hwa
  have hb : sqDist w (D.center b) ≤ D.rho ^ 2 := cell_distance_le D.covering hwb
  have htri : sqDist (D.center a) (D.center b) ≤
      2 * (sqDist w (D.center a) + sqDist w (D.center b)) := by
    dsimp [sqDist]
    nlinarith [sq_nonneg ((D.center a).1 + (D.center b).1 - 2 * w.1),
      sq_nonneg ((D.center a).2 + (D.center b).2 - 2 * w.2)]
  linarith

theorem scaled_voronoiAdjacent_sqDist_lt {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {a b : Fin D.m} (hab : VoronoiAdjacent D.center a b) :
    sqDist (scaledCenter D a) (scaledCenter D b) < 4 * upperRadius ^ 2 := by
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hU
  have h1 := voronoiAdjacent_sqDist_le D hab
  rw [scaledCenter, scaledCenter, sqDist_smul]
  have h2 : scaleFactor D.rho ^ 2 * sqDist (D.center a) (D.center b) ≤
      scaleFactor D.rho ^ 2 * (4 * D.rho ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hlam_sq : scaleFactor D.rho ^ 2 < 1 := by nlinarith [hlam.1, hlam.2]
  have hrho_sq : D.rho ^ 2 < upperRadius ^ 2 := by nlinarith [D.radius_nonneg, hU]
  have h3 : scaleFactor D.rho ^ 2 * (4 * D.rho ^ 2) < 4 * upperRadius ^ 2 := by
    nlinarith [sq_nonneg D.rho, sq_nonneg (scaleFactor D.rho)]
  exact h2.trans_lt h3

theorem scaled_voronoiAdjacent_length_lt {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {a b : Fin D.m} (hab : VoronoiAdjacent D.center a b) :
    length (vsub (scaledCenter D b) (scaledCenter D a)) < 2 * upperRadius := by
  have hsq := scaled_voronoiAdjacent_sqDist_lt D hU hab
  have heq : sqNorm (vsub (scaledCenter D b) (scaledCenter D a)) =
      sqDist (scaledCenter D a) (scaledCenter D b) := by
    dsimp [sqNorm, vsub, sqDist]; ring
  have h2 : length (vsub (scaledCenter D b) (scaledCenter D a)) ^ 2 < (2 * upperRadius) ^ 2 := by
    rw [length_sq, heq]; linarith
  nlinarith [length_nonneg (vsub (scaledCenter D b) (scaledCenter D a)), upperRadius_pos]

theorem scaled_two_step_sqDist_lt {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {a u b : Fin D.m}
    (hau : VoronoiAdjacent D.center a u) (hub : VoronoiAdjacent D.center u b) :
    sqDist (scaledCenter D a) (scaledCenter D b) < 16 * upperRadius ^ 2 := by
  have h1 := scaled_voronoiAdjacent_sqDist_lt D hU hau
  have h2 := scaled_voronoiAdjacent_sqDist_lt D hU hub
  have htri : sqDist (scaledCenter D a) (scaledCenter D b) ≤
      2 * (sqDist (scaledCenter D a) (scaledCenter D u) +
        sqDist (scaledCenter D u) (scaledCenter D b)) := by
    dsimp [sqDist]
    nlinarith [sq_nonneg ((scaledCenter D a).1 + (scaledCenter D b).1 - 2 * (scaledCenter D u).1),
      sq_nonneg ((scaledCenter D a).2 + (scaledCenter D b).2 - 2 * (scaledCenter D u).2)]
  linarith

theorem scaled_consecutive_owner_sqDist_lt {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (D.boundary.next k))) < 4 * upperRadius ^ 2 := by
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hU
  let q := D.boundary.switch k
  have ha : sqDist q (D.center (D.boundary.owner k)) ≤ D.rho ^ 2 := (D.anchor_rods k).2
  have hb : sqDist q (D.center (D.boundary.owner (D.boundary.next k))) ≤ D.rho ^ 2 :=
    D.boundary.switch_equidistant k ▸ ha
  have htri : sqDist (D.center (D.boundary.owner k))
      (D.center (D.boundary.owner (D.boundary.next k))) ≤
      2 * (sqDist q (D.center (D.boundary.owner k)) +
        sqDist q (D.center (D.boundary.owner (D.boundary.next k)))) := by
    dsimp [sqDist]
    nlinarith [sq_nonneg ((D.center (D.boundary.owner k)).1 +
        (D.center (D.boundary.owner (D.boundary.next k))).1 - 2 * q.1),
      sq_nonneg ((D.center (D.boundary.owner k)).2 +
        (D.center (D.boundary.owner (D.boundary.next k))).2 - 2 * q.2)]
  rw [scaledCenter, scaledCenter, sqDist_smul]
  have h2 : scaleFactor D.rho ^ 2 * sqDist (D.center (D.boundary.owner k))
      (D.center (D.boundary.owner (D.boundary.next k))) ≤
      scaleFactor D.rho ^ 2 * (4 * D.rho ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hlam_sq : scaleFactor D.rho ^ 2 < 1 := by nlinarith [hlam.1, hlam.2]
  have hrho_sq : D.rho ^ 2 < upperRadius ^ 2 := by nlinarith [D.radius_nonneg, hU]
  have h3 : scaleFactor D.rho ^ 2 * (4 * D.rho ^ 2) < 4 * upperRadius ^ 2 := by
    nlinarith [sq_nonneg D.rho, sq_nonneg (scaleFactor D.rho)]
  exact h2.trans_lt h3

/-! ## Section 2: Boundary Edge Physical-to-Oracle Theorem (`C_ij`, `D_cut`, `C_e2`, `C_leaf`) -/

/-- Physical signed-area + angle + edge-length + radial/footprint potential functional
on any two scaled boundary centers `(p, q)` at scale `U = upperRadius`. -/
def physicalBoundaryWeight (sp : BoundarySpec) (p q : Point) : ℝ :=
  let δ := Geometry.Basic.SignedAngle.value p q
  let ηi := angle (vsub (0, 0) p) (vsub q p)
  let ηj := angle (vsub p q) (vsub (0, 0) q)
  let si := length p / upperRadius
  let sj := length q / upperRadius
  let area := cross p q / (2 * upperRadius ^ 2)
  let ang := (sp.L : ℝ) * δ - (sp.pi : ℝ) * ηi - (sp.pj : ℝ) * ηj
  let edge := (sp.lx : ℝ) * (sqDist p q / (4 * upperRadius ^ 2)) +
    (sp.le : ℝ) * (length (vsub q p) / (2 * upperRadius))
  let phiI := (sp.p1i : ℝ) * si + (sp.p2i : ℝ) * si ^ 2
  let phiJ := (sp.p1j : ℝ) * sj + (sp.p2j : ℝ) * sj ^ 2
  let psiI := (sp.wi : ℝ) * (halfAngle upperRadius p - Real.arcsin upperRadius)
  let psiJ := (sp.wj : ℝ) * (halfAngle upperRadius q - Real.arcsin upperRadius)
  ((ang - area - edge) + (phiI - phiJ)) + (psiI + psiJ)

/-- Physical boundary weight on an ordered pair of boundary owners `(k1, k2)` of `D`. -/
def boundaryEdgeWeight {n : ℕ} {R : ℝ} (sp : BoundarySpec)
    (D : RadialStrictVoronoiCover n R) (k1 k2 : Fin D.B) : ℝ :=
  physicalBoundaryWeight sp
    (scaledCenter D (D.boundary.owner k1)) (scaledCenter D (D.boundary.owner k2))

/-- **Exact Physical-to-Oracle Boundary Functional Identity**:
`physicalBoundaryWeight sp p q = BoundaryOracle.boundaryObj sp s_p s_q β_p β_q δ η_i`
for any positively oriented pair of distinct nonzero scaled points `(p, q)`. -/
theorem physicalBoundaryWeight_eq_boundaryObj {sp : BoundarySpec} (hQ : AtScaleU30 sp)
    {p q : Point} (hp : 0 < length p) (hq : 0 < length q)
    (hcr : 0 ≤ cross p q) (hpq : 0 < sqDist p q) :
    physicalBoundaryWeight sp p q =
      boundaryObj sp (length p / upperRadius) (length q / upperRadius)
        (betaOfS Q0 (length p / upperRadius)) (betaOfS Q0 (length q / upperRadius))
        (Geometry.Basic.SignedAngle.value p q) (angle (vsub (0, 0) p) (vsub q p)) := by
  have hval : Geometry.Basic.SignedAngle.value p q = angle p q := by
    unfold Geometry.Basic.SignedAngle.value; simp [hcr]
  have harea : cross p q / (2 * upperRadius ^ 2) =
      (length p / upperRadius) * (length q / upperRadius) * Real.sin (angle p q) / 2 := by
    rw [cross_eq_of_nonneg hcr]; ring
  have hetaJ : angle (vsub p q) (vsub (0, 0) q) =
      Real.pi - angle p q - angle (vsub (0, 0) p) (vsub q p) := by
    linarith [star_angle_sum_eq_pi hp hq hpq]
  have hsq : sqDist p q / (4 * upperRadius ^ 2) =
      chordSq (length p / upperRadius) (length q / upperRadius) (angle p q) / 4 := by
    rw [← sqDist_div_U_sq_eq_chordSq]; ring
  have hlen := length_vsub_div_two_U_eq_halfChord p q
  have hbp := betaOfS_eq_halfAngle hp
  have hbq := betaOfS_eq_halfAngle hq
  unfold physicalBoundaryWeight boundaryObj
  dsimp only
  have hQs : (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0 := hQ
  rw [hQs, alphaMax_Q0_eq, hval, harea, hetaJ, hsq, hlen, hbp, hbq]

/-! ### Multi-Step Boundary Chain Polar-Angle Additivity (`r = 1, 2, 3`) -/

/-- Advance `r` steps CCW along the boundary owner cycle starting from `k`. -/
def ownerStep {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (r : ℕ) (k : Fin D.B) : Fin D.B :=
  D.boundary.next^[r] k

/-- Cumulative CCW polar angle across `r` consecutive boundary steps starting from `k`. -/
def chainPolarSpan {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (r : ℕ) (k : Fin D.B) : ℝ :=
  ∑ t : Fin r, scaledPolarGap D (ownerStep D t.val k)

private theorem positive_chain_angle_add :
    ∀ (r : ℕ) (p : ℕ → Point), 1 ≤ r →
      (∀ t < r, 0 < cross (p t) (p (t + 1))) →
      (∑ t : Fin r, angle (p t.val) (p (t.val + 1))) < Real.pi →
      0 < cross (p 0) (p r) ∧
      angle (p 0) (p r) = ∑ t : Fin r, angle (p t.val) (p (t.val + 1)) := by
  intro r
  induction r with
  | zero => intro _ h1; omega
  | succ m ih =>
    intro p _ hcr hsum
    cases m with
    | zero =>
      change 0 < cross (p 0) (p 1) ∧ angle (p 0) (p 1) = ∑ t : Fin 1, angle (p t.val) (p (t.val + 1))
      rw [Fin.sum_univ_one]
      exact ⟨hcr 0 (by omega), rfl⟩
    | succ k =>
      have hsplit : (∑ t : Fin (k + 2), angle (p t.val) (p (t.val + 1))) =
          (∑ t : Fin (k + 1), angle (p t.val) (p (t.val + 1))) +
          angle (p (k + 1)) (p (k + 2)) := Fin.sum_univ_castSucc _
      have hlast_pos : 0 < angle (p (k + 1)) (p (k + 2)) :=
        (angle_pos_lt_pi_of_cross_pos (hcr (k + 1) (by omega))).1
      have hsub_lt : (∑ t : Fin (k + 1), angle (p t.val) (p (t.val + 1))) < Real.pi := by
        linarith
      obtain ⟨hcr_prev, hang_prev⟩ :=
        ih p (by omega) (fun t ht => hcr t (by omega)) hsub_lt
      have hprev_pos : 0 < angle (p 0) (p (k + 1)) :=
        (angle_pos_lt_pi_of_cross_pos hcr_prev).1
      have htot_pos : 0 < angle (p 0) (p (k + 1)) + angle (p (k + 1)) (p (k + 2)) := by linarith
      have htot_lt : angle (p 0) (p (k + 1)) + angle (p (k + 1)) (p (k + 2)) < Real.pi := by
        linarith
      have hsin_eq := sin_sum_scaled hcr_prev (hcr (k + 1) (by omega))
      have hlen0 : 0 < length (p 0) := (lengths_pos_of_cross_pos hcr_prev).1
      have hlen2 : 0 < length (p (k + 2)) := (lengths_pos_of_cross_pos (hcr (k + 1) (by omega))).2
      have hsin_pos : 0 < Real.sin (angle (p 0) (p (k + 1)) + angle (p (k + 1)) (p (k + 2))) :=
        Real.sin_pos_of_pos_of_lt_pi htot_pos htot_lt
      have hcr_new : 0 < cross (p 0) (p (k + 2)) := by
        rw [← hsin_eq]; positivity
      have hang_new := angle_add_of_cross_pos hcr_prev (hcr (k + 1) (by omega)) hcr_new
      exact ⟨hcr_new, by linarith⟩

theorem chainPolarSpan_upper {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    ∀ r : ℕ, 1 ≤ r →
      chainPolarSpan D r k ≤
        scaledFootprintHalfAngle D (D.boundary.owner k) +
        (2 * ((r - 1 : ℕ) : ℝ)) * alphaMax Q0 +
        scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D r k)) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero =>
      change (∑ t : Fin 1, scaledPolarGap D (ownerStep D t.val k)) ≤
        scaledFootprintHalfAngle D (D.boundary.owner k) + (2 * ((0 : ℕ) : ℝ)) * alphaMax Q0 +
        scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 1 k))
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, ownerStep, Function.iterate_zero, id_eq, Function.iterate_one,
        Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact (lemma_B3_scaled D hU k).2
    | succ j =>
      have hsplit : chainPolarSpan D (j + 2) k =
          chainPolarSpan D (j + 1) k + scaledPolarGap D (ownerStep D (j + 1) k) := by
        unfold chainPolarSpan
        exact Fin.sum_univ_castSucc _
      have hprev := ih (by omega)
      have hstep := (lemma_B3_scaled D hU (ownerStep D (j + 1) k)).2
      have hnext_eq : D.boundary.next (ownerStep D (j + 1) k) = ownerStep D (j + 2) k := by
        unfold ownerStep
        exact (Function.iterate_succ_apply' D.boundary.next (j + 1) k).symm
      rw [hnext_eq] at hstep
      have hmid := (scaledFootprintHalfAngle_mem D hU (ownerStep D (j + 1) k)).2
      rw [hsplit]
      have hcast : (((j + 1 : ℕ) : ℝ)) = ((j : ℕ) : ℝ) + 1 := by push_cast; ring
      have hsub1 : j + 2 - 1 = j + 1 := by omega
      have hsub2 : j + 1 - 1 = j := by omega
      rw [hsub1, hcast]
      rw [hsub2] at hprev
      linarith

/-- **Multi-step CCW boundary chain theorem (`r ∈ {1, 2, 3}`)**:
for `1 ≤ r ≤ 3`, the scaled chord from owner `k` to owner `ownerStep D r k` is
strictly positively oriented, its polar gap equals `chainPolarSpan D r k ∈ (0, π)`,
and it satisfies the cut-chord angular cap `β'_i + 2(r - 1) α_0 + β'_j`. -/
theorem chain_polar_span_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    let p := scaledCenter D (D.boundary.owner k)
    let q := scaledCenter D (D.boundary.owner (ownerStep D r k))
    0 < cross p q ∧
    Geometry.Basic.SignedAngle.value p q = chainPolarSpan D r k ∧
    angle p q = chainPolarSpan D r k ∧
    0 < chainPolarSpan D r k ∧
    chainPolarSpan D r k < Real.pi ∧
    chainPolarSpan D r k ≤
      scaledFootprintHalfAngle D (D.boundary.owner k) +
      (2 * ((r - 1 : ℕ) : ℝ)) * alphaMax Q0 +
      scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D r k)) := by
  intro p q
  have hB4 := lemma_B4_ccw_order D hU
  let seq : ℕ → Point := fun t => scaledCenter D (D.boundary.owner (ownerStep D t k))
  have hstep_next (t : ℕ) : D.boundary.next (ownerStep D t k) = ownerStep D (t + 1) k :=
    (Function.iterate_succ_apply' D.boundary.next t k).symm
  have hcr_step (t : ℕ) : 0 < cross (seq t) (seq (t + 1)) := by
    dsimp [seq]; rw [← hstep_next t]; exact hB4.2.1 (ownerStep D t k)
  have hang_step (t : ℕ) : angle (seq t) (seq (t + 1)) = scaledPolarGap D (ownerStep D t k) := by
    dsimp [seq]; rw [← hstep_next t]
    unfold scaledPolarGap Geometry.Basic.SignedAngle.value
    simp [(hB4.2.1 (ownerStep D t k)).le]
  have hupper := chainPolarSpan_upper D hU k r hr1
  have hbi := (scaledFootprintHalfAngle_mem D hU k).2
  have hbj := (scaledFootprintHalfAngle_mem D hU (ownerStep D r k)).2
  have hspan_lt_pi : chainPolarSpan D r k < Real.pi := by
    have hrm1 : ((r - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show r - 1 ≤ 2 by omega)
    have ha0 := alphaMax_Q0_nonneg
    have h6 := six_mul_alphaMax_Q0_lt_pi
    nlinarith
  have hsum_eq : (∑ t : Fin r, angle (seq t.val) (seq (t.val + 1))) = chainPolarSpan D r k := by
    unfold chainPolarSpan
    refine Finset.sum_congr rfl fun t _ => hang_step t.val
  have hpos_sum : 0 < chainPolarSpan D r k := by
    unfold chainPolarSpan
    exact Finset.sum_pos (fun t _ => hB4.2.2.1 (ownerStep D t.val k))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨hcr, hang⟩ := positive_chain_angle_add r seq hr1 (fun t _ => hcr_step t)
    (hsum_eq.symm ▸ hspan_lt_pi)
  have hp_eq : seq 0 = p := rfl
  have hq_eq : seq r = q := rfl
  rw [hp_eq, hq_eq] at hcr hang
  rw [hsum_eq] at hang
  have hval : Geometry.Basic.SignedAngle.value p q = chainPolarSpan D r k := by
    unfold Geometry.Basic.SignedAngle.value; simp [hcr.le, hang]
  exact ⟨hcr, hval, hang, hpos_sum, hspan_lt_pi, hupper⟩

/-- **Ordinary Boundary Edge Domain Theorem (`C_ij`)**:
every consecutive scaled boundary edge `(k, next k)` lies in `BoundaryDomain sp`
(both with `enforceLo = true` and `enforceLo = false`) and satisfies the exact
angular and Law-of-Cosines bounds. -/
theorem ordinary_boundary_domain {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : BoundarySpec} (hQ : AtScaleU30 sp)
    (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ)) (k : Fin D.B) :
    let i := D.boundary.owner k
    let j := D.boundary.owner (D.boundary.next k)
    let si := scaledNormRadius D i
    let sj := scaledNormRadius D j
    let δ := scaledPolarGap D k
    let ηi := starAngleLeft D k
    BoundaryDomain sp si sj δ ηi ∧
    |betaOfS Q0 si - betaOfS Q0 sj| ≤ δ ∧
    δ ≤ min (betaOfS Q0 si + (sp.cutMult : ℝ) * alphaMax Q0 + betaOfS Q0 sj)
      (deltaLen si sj (sp.lMaxSq : ℝ)) := by
  intro i j si sj δ ηi
  have hbi := lemma_B1_radial_band D hU k
  have hbj := lemma_B1_radial_band D hU (D.boundary.next k)
  have hB3 := lemma_B3_scaled D hU k
  have hB4 := lemma_B4_ccw_order D hU
  have hcr := hB4.2.1 k
  have hgap_pos := hB4.2.2.1 k
  have hgap_eq : δ = angle (scaledCenter D i) (scaledCenter D j) := by
    unfold δ scaledPolarGap Geometry.Basic.SignedAngle.value
    simp [i, j, hcr.le]
  have hgap_lt_pi : δ < Real.pi := by
    rw [hgap_eq]; exact (angle_pos_lt_pi_of_cross_pos hcr).2
  have hbetai := betaOfS_scaledNormRadius D hU k
  have hbetaj := betaOfS_scaledNormRadius D hU (D.boundary.next k)
  have hsq_lt := scaled_consecutive_owner_sqDist_lt D hU k
  have hch_lt : chordSq si sj δ < 4 := by
    rw [hgap_eq]
    have h := sqDist_div_U_sq_eq_chordSq (scaledCenter D i) (scaledCenter D j)
    change sqDist (scaledCenter D i) (scaledCenter D j) / upperRadius ^ 2 = chordSq si sj _ at h
    rw [← h, div_lt_iff₀ (sq_pos_of_pos upperRadius_pos)]
    exact hsq_lt
  have hch_le : chordSq si sj δ ≤ (sp.lMaxSq : ℝ) := hch_lt.le.trans hlmax
  have hsq_pos : 0 < sqDist (scaledCenter D i) (scaledCenter D j) := by
    by_contra! h0
    have hzero : sqDist (scaledCenter D i) (scaledCenter D j) = 0 :=
      le_antisymm h0 (by dsimp [sqDist]; positivity)
    have heq : scaledCenter D i = scaledCenter D j := by
      apply Prod.ext <;> dsimp [sqDist] at hzero <;> nlinarith
    have hcr0 : cross (scaledCenter D i) (scaledCenter D j) = 0 := by
      rw [heq]; dsimp [cross]; ring
    linarith
  have heta_eq : ηi = geomEtaI si sj δ := by
    rw [hgap_eq]
    exact star_angle_left_eq_geomEtaI (scaled_owner_length_pos D hU k) hsq_pos
  have hhi_ang : δ ≤ betaOfS Q0 si + (sp.cutMult : ℝ) * alphaMax Q0 + betaOfS Q0 sj := by
    rw [hbetai, hbetaj]
    have hcm : 0 ≤ (sp.cutMult : ℝ) * alphaMax Q0 := mul_nonneg (Nat.cast_nonneg _) alphaMax_Q0_nonneg
    linarith [hB3.2]
  have hdiff_le : (si - sj) ^ 2 ≤ (sp.lMaxSq : ℝ) := by
    have hch_ge : (si - sj) ^ 2 ≤ chordSq si sj δ := by
      unfold chordSq
      have hsi_pos : 0 < si := div_pos (scaled_owner_length_pos D hU k) upperRadius_pos
      have hsj_pos : 0 < sj := div_pos (scaled_owner_length_pos D hU (D.boundary.next k)) upperRadius_pos
      nlinarith [mul_nonneg (mul_pos hsi_pos hsj_pos).le (sq_nonneg (Real.sin (δ / 2)))]
    exact hch_ge.trans hch_le
  have hsi_pos : 0 < si := div_pos (scaled_owner_length_pos D hU k) upperRadius_pos
  have hsj_pos : 0 < sj := div_pos (scaled_owner_length_pos D hU (D.boundary.next k)) upperRadius_pos
  have hd_len : δ ≤ deltaLen si sj (sp.lMaxSq : ℝ) :=
    (chordSq_le_iff_le_deltaLen hsi_pos hsj_pos hgap_pos.le hgap_lt_pi.le hdiff_le).mp hch_le
  have hQs : (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0 := hQ
  refine ⟨?_, ?_, le_min hhi_ang hd_len⟩
  · unfold BoundaryDomain
    rw [hQs]
    exact ⟨hbi.1.le, hbi.2.le, hbj.1.le, hbj.2.le, hgap_pos.le, hgap_lt_pi.le,
      fun _ => by rw [hbetai, hbetaj]; exact hB3.1,
      hhi_ang, hch_le, (angle_mem_Icc _ _).1, (angle_mem_Icc _ _).2, fun _ => heta_eq⟩
  · rw [hbetai, hbetaj]; exact hB3.1

/-- **General Cut-Chord / Leaf Domain Theorem (`D_cut`, `C_e2`, `C_leaf`)**:
for any `1 ≤ r ≤ 3` step boundary chord with `2(r - 1) ≤ sp.cutMult`, `sp.enforceLo = false`,
and chord squared-length bound `sqDist ≤ sp.lMaxSq * U²`, the scaled owner pair lies in
`BoundaryDomain sp` and satisfies `0 < δ ≤ min(β'_i + cutMult α_0 + β'_j, δ_len)`. -/
theorem cut_chord_boundary_domain {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : BoundarySpec} (hQ : AtScaleU30 sp)
    (henf : sp.enforceLo = false) {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hcm : 2 * (r - 1) ≤ sp.cutMult) (k : Fin D.B)
    (hdist : sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (ownerStep D r k))) ≤
      (sp.lMaxSq : ℝ) * upperRadius ^ 2) :
    let i := D.boundary.owner k
    let j := D.boundary.owner (ownerStep D r k)
    let p := scaledCenter D i
    let q := scaledCenter D j
    let si := scaledNormRadius D i
    let sj := scaledNormRadius D j
    let δ := Geometry.Basic.SignedAngle.value p q
    let ηi := angle (vsub (0, 0) p) (vsub q p)
    BoundaryDomain sp si sj δ ηi ∧
    0 < δ ∧
    δ ≤ min (betaOfS Q0 si + (sp.cutMult : ℝ) * alphaMax Q0 + betaOfS Q0 sj)
      (deltaLen si sj (sp.lMaxSq : ℝ)) := by
  intro i j p q si sj δ ηi
  have hbi := lemma_B1_radial_band D hU k
  have hbj := lemma_B1_radial_band D hU (ownerStep D r k)
  obtain ⟨hcr, hval, hang, hpos, hlt_pi, hupper⟩ := chain_polar_span_eq D hU k hr1 hr3
  have hbetai := betaOfS_scaledNormRadius D hU k
  have hbetaj := betaOfS_scaledNormRadius D hU (ownerStep D r k)
  have hgap_eq : δ = angle p q := by dsimp [δ, p, q, i, j]; rw [hval, hang]
  have hδ_pos : 0 < δ := by dsimp [δ, p, q, i, j]; rw [hval]; exact hpos
  have hδ_lt_pi : δ < Real.pi := by dsimp [δ, p, q, i, j]; rw [hval]; exact hlt_pi
  have hch_le : chordSq si sj δ ≤ (sp.lMaxSq : ℝ) := by
    rw [hgap_eq]
    have h := sqDist_div_U_sq_eq_chordSq p q
    change sqDist p q / upperRadius ^ 2 = chordSq si sj (angle p q) at h
    rw [← h, div_le_iff₀ (sq_pos_of_pos upperRadius_pos)]
    exact hdist
  have hsq_pos : 0 < sqDist p q := by
    by_contra! h0
    have hzero : sqDist p q = 0 := le_antisymm h0 (by dsimp [sqDist]; positivity)
    have heq : p = q := by apply Prod.ext <;> dsimp [sqDist] at hzero <;> nlinarith
    have hcr0 : cross p q = 0 := by rw [heq]; dsimp [cross]; ring
    linarith
  have heta_eq : ηi = geomEtaI si sj δ := by
    rw [hgap_eq]
    exact star_angle_left_eq_geomEtaI (scaled_owner_length_pos D hU k) hsq_pos
  have hhi_ang : δ ≤ betaOfS Q0 si + (sp.cutMult : ℝ) * alphaMax Q0 + betaOfS Q0 sj := by
    dsimp [δ, p, q, si, sj, i, j]
    rw [hbetai, hbetaj, hval]
    have hcmR : (2 * ((r - 1 : ℕ) : ℝ)) ≤ (sp.cutMult : ℝ) := by exact_mod_cast hcm
    have hmul := mul_le_mul_of_nonneg_right hcmR alphaMax_Q0_nonneg
    linarith
  have hsi_pos : 0 < si := div_pos (scaled_owner_length_pos D hU k) upperRadius_pos
  have hsj_pos : 0 < sj := div_pos (scaled_owner_length_pos D hU (ownerStep D r k)) upperRadius_pos
  have hdiff_le : (si - sj) ^ 2 ≤ (sp.lMaxSq : ℝ) := by
    have hch_ge : (si - sj) ^ 2 ≤ chordSq si sj δ := by
      unfold chordSq
      nlinarith [mul_nonneg (mul_pos hsi_pos hsj_pos).le (sq_nonneg (Real.sin (δ / 2)))]
    exact hch_ge.trans hch_le
  have hd_len : δ ≤ deltaLen si sj (sp.lMaxSq : ℝ) :=
    (chordSq_le_iff_le_deltaLen hsi_pos hsj_pos hδ_pos.le hδ_lt_pi.le hdiff_le).mp hch_le
  have hQs : (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0 := hQ
  refine ⟨?_, hδ_pos, le_min hhi_ang hd_len⟩
  unfold BoundaryDomain
  rw [hQs]
  refine ⟨hbi.1.le, hbi.2.le, hbj.1.le, hbj.2.le, hδ_pos.le, hδ_lt_pi.le,
    (fun h => by rw [henf] at h; cases h),
    hhi_ang, hch_le, (angle_mem_Icc _ _).1, (angle_mem_Icc _ _).2, fun _ => heta_eq⟩

/-- **Unconditional `D_cut` (`r = 2, cutMult ≥ 2, lMaxSq ≥ 4`) domain theorem**
from a Voronoi cut-edge `O_k ~ O_{k+2}`. -/
theorem dcut_boundary_domain {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : BoundarySpec} (hQ : AtScaleU30 sp)
    (henf : sp.enforceLo = false) (hcm : 2 ≤ sp.cutMult) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
    (k : Fin D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner k)
      (D.boundary.owner (ownerStep D 2 k))) :
    BoundaryDomain sp
      (scaledNormRadius D (D.boundary.owner k))
      (scaledNormRadius D (D.boundary.owner (ownerStep D 2 k)))
      (Geometry.Basic.SignedAngle.value (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D 2 k))))
      (angle (vsub (0, 0) (scaledCenter D (D.boundary.owner k)))
        (vsub (scaledCenter D (D.boundary.owner (ownerStep D 2 k)))
          (scaledCenter D (D.boundary.owner k)))) := by
  have hdist : sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (ownerStep D 2 k))) ≤
      (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
    (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
      (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
  exact (cut_chord_boundary_domain D hU hQ henf (r := 2) (by omega) (by omega) hcm k hdist).1

/-- **Unconditional `C_e2` (`r = 3, cutMult ≥ 4, lMaxSq ≥ 4`) domain theorem**
from a Voronoi 2-skip cut-edge `O_k ~ O_{k+3}`. -/
theorem ce2_boundary_domain {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : BoundarySpec} (hQ : AtScaleU30 sp)
    (henf : sp.enforceLo = false) (hcm : 4 ≤ sp.cutMult) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
    (k : Fin D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner k)
      (D.boundary.owner (ownerStep D 3 k))) :
    BoundaryDomain sp
      (scaledNormRadius D (D.boundary.owner k))
      (scaledNormRadius D (D.boundary.owner (ownerStep D 3 k)))
      (Geometry.Basic.SignedAngle.value (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D 3 k))))
      (angle (vsub (0, 0) (scaledCenter D (D.boundary.owner k)))
        (vsub (scaledCenter D (D.boundary.owner (ownerStep D 3 k)))
          (scaledCenter D (D.boundary.owner k)))) := by
  have hdist : sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (ownerStep D 3 k))) ≤
      (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
    (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
      (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
  exact (cut_chord_boundary_domain D hU hQ henf (r := 3) (by omega) (by omega) hcm k hdist).1

/-- **Unconditional `C_leaf` (`r ∈ {2, 3}, lMaxSq ≥ 16`) domain theorem**
from a 2-step Voronoi path `O_k ~ u ~ O_{k+r}` through the virtual leaf parent/vertex. -/
theorem cleaf_boundary_domain {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : BoundarySpec} (hQ : AtScaleU30 sp)
    (henf : sp.enforceLo = false) {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hcm : 2 * (r - 1) ≤ sp.cutMult) (hlmax : (16 : ℝ) ≤ (sp.lMaxSq : ℝ))
    (k : Fin D.B) {u : Fin D.m}
    (hau : VoronoiAdjacent D.center (D.boundary.owner k) u)
    (hub : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D r k))) :
    BoundaryDomain sp
      (scaledNormRadius D (D.boundary.owner k))
      (scaledNormRadius D (D.boundary.owner (ownerStep D r k)))
      (Geometry.Basic.SignedAngle.value (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D r k))))
      (angle (vsub (0, 0) (scaledCenter D (D.boundary.owner k)))
        (vsub (scaledCenter D (D.boundary.owner (ownerStep D r k)))
          (scaledCenter D (D.boundary.owner k)))) := by
  have hdist : sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (ownerStep D r k))) ≤
      (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
    (scaled_two_step_sqDist_lt D hU hau hub).le.trans
      (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
  exact (cut_chord_boundary_domain D hU hQ henf hr1 hr3 hcm k hdist).1

/-- **Unconditional Ordinary Boundary Certification Transfer (Tree)**:
`BoundaryOracle.checkBoundaryTree sp boundRaw t = true → boundaryEdgeWeight sp D k (next k) ≤ boundRaw / S`. -/
theorem ordinary_boundary_le_of_checkTree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : BoundarySpec} {boundRaw : Int} {t : BoxTree 3}
    (hQ : AtScaleU30 sp) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
    (hcert : checkBoundaryTree sp boundRaw t = true) (k : Fin D.B) :
    boundaryEdgeWeight sp D k (D.boundary.next k) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hdom := (ordinary_boundary_domain D hU hQ hlmax k).1
  have hbound := checkBoundaryTree_sound hcert hdom
  have hQs : (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0 := hQ
  dsimp only at hbound
  rw [hQs] at hbound
  have hcr := (lemma_B4_ccw_order D hU).2.1 k
  have hsq_pos : 0 < sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by
    by_contra! h0
    have hzero : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) = 0 :=
      le_antisymm h0 (by dsimp [sqDist]; positivity)
    have heq : scaledCenter D (D.boundary.owner k) =
        scaledCenter D (D.boundary.owner (D.boundary.next k)) := by
      apply Prod.ext <;> dsimp [sqDist] at hzero <;> nlinarith
    have hcr0 : cross (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) = 0 := by
      rw [heq]; dsimp [cross]; ring
    linarith
  have heq := physicalBoundaryWeight_eq_boundaryObj hQ
    (scaled_owner_length_pos D hU k) (scaled_owner_length_pos D hU (D.boundary.next k))
    hcr.le hsq_pos
  unfold boundaryEdgeWeight
  rw [heq]
  exact hbound

/-- **Unconditional Ordinary Boundary Certification Transfer (Adaptive)**:
`BoundaryOracle.autoCheckBoundary sp boundRaw depth = true → boundaryEdgeWeight sp D k (next k) ≤ boundRaw / S`. -/
theorem ordinary_boundary_le_of_autoCheck {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : BoundarySpec} {boundRaw : Int} {depth : Nat}
    (hQ : AtScaleU30 sp) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
    (hcert : autoCheckBoundary sp boundRaw depth = true) (k : Fin D.B) :
    boundaryEdgeWeight sp D k (D.boundary.next k) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hdom := (ordinary_boundary_domain D hU hQ hlmax k).1
  have hbound := autoCheckBoundary_sound hcert hdom
  have hQs : (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0 := hQ
  dsimp only at hbound
  rw [hQs] at hbound
  have hcr := (lemma_B4_ccw_order D hU).2.1 k
  have hsq_pos : 0 < sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by
    by_contra! h0
    have hzero : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) = 0 :=
      le_antisymm h0 (by dsimp [sqDist]; positivity)
    have heq : scaledCenter D (D.boundary.owner k) =
        scaledCenter D (D.boundary.owner (D.boundary.next k)) := by
      apply Prod.ext <;> dsimp [sqDist] at hzero <;> nlinarith
    have hcr0 : cross (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) = 0 := by
      rw [heq]; dsimp [cross]; ring
    linarith
  have heq := physicalBoundaryWeight_eq_boundaryObj hQ
    (scaled_owner_length_pos D hU k) (scaled_owner_length_pos D hU (D.boundary.next k))
    hcr.le hsq_pos
  unfold boundaryEdgeWeight
  rw [heq]
  exact hbound

/-- **Unconditional Cut-Chord / Leaf Certification Transfer (Tree)** covering
`D_cut`, `C_e2`, and `C_leaf`. -/
theorem cut_chord_le_of_checkTree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : BoundarySpec} {boundRaw : Int} {t : BoxTree 3}
    (hQ : AtScaleU30 sp) (henf : sp.enforceLo = false)
    {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hcm : 2 * (r - 1) ≤ sp.cutMult)
    (k : Fin D.B)
    (hdist : sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (ownerStep D r k))) ≤
      (sp.lMaxSq : ℝ) * upperRadius ^ 2)
    (hcert : checkBoundaryTree sp boundRaw t = true) :
    boundaryEdgeWeight sp D k (ownerStep D r k) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hdom := (cut_chord_boundary_domain D hU hQ henf hr1 hr3 hcm k hdist).1
  have hbound := checkBoundaryTree_sound hcert hdom
  have hQs : (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0 := hQ
  dsimp only at hbound
  rw [hQs] at hbound
  have hcr := (chain_polar_span_eq D hU k hr1 hr3).1
  have hsq_pos : 0 < sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (ownerStep D r k))) := by
    by_contra! h0
    have hzero : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D r k))) = 0 :=
      le_antisymm h0 (by dsimp [sqDist]; positivity)
    have heq : scaledCenter D (D.boundary.owner k) =
        scaledCenter D (D.boundary.owner (ownerStep D r k)) := by
      apply Prod.ext <;> dsimp [sqDist] at hzero <;> nlinarith
    have hcr0 : cross (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D r k))) = 0 := by
      rw [heq]; dsimp [cross]; ring
    linarith
  have heq := physicalBoundaryWeight_eq_boundaryObj hQ
    (scaled_owner_length_pos D hU k) (scaled_owner_length_pos D hU (ownerStep D r k))
    hcr.le hsq_pos
  unfold boundaryEdgeWeight
  rw [heq]
  exact hbound

/-- **Unconditional Cut-Chord / Leaf Certification Transfer (Adaptive)** covering
`D_cut`, `C_e2`, and `C_leaf`. -/
theorem cut_chord_le_of_autoCheck {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : BoundarySpec} {boundRaw : Int} {depth : Nat}
    (hQ : AtScaleU30 sp) (henf : sp.enforceLo = false)
    {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hcm : 2 * (r - 1) ≤ sp.cutMult)
    (k : Fin D.B)
    (hdist : sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (ownerStep D r k))) ≤
      (sp.lMaxSq : ℝ) * upperRadius ^ 2)
    (hcert : autoCheckBoundary sp boundRaw depth = true) :
    boundaryEdgeWeight sp D k (ownerStep D r k) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hdom := (cut_chord_boundary_domain D hU hQ henf hr1 hr3 hcm k hdist).1
  have hbound := autoCheckBoundary_sound hcert hdom
  have hQs : (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0 := hQ
  dsimp only at hbound
  rw [hQs] at hbound
  have hcr := (chain_polar_span_eq D hU k hr1 hr3).1
  have hsq_pos : 0 < sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (ownerStep D r k))) := by
    by_contra! h0
    have hzero : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D r k))) = 0 :=
      le_antisymm h0 (by dsimp [sqDist]; positivity)
    have heq : scaledCenter D (D.boundary.owner k) =
        scaledCenter D (D.boundary.owner (ownerStep D r k)) := by
      apply Prod.ext <;> dsimp [sqDist] at hzero <;> nlinarith
    have hcr0 : cross (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D r k))) = 0 := by
      rw [heq]; dsimp [cross]; ring
    linarith
  have heq := physicalBoundaryWeight_eq_boundaryObj hQ
    (scaled_owner_length_pos D hU k) (scaled_owner_length_pos D hU (ownerStep D r k))
    hcr.le hsq_pos
  unfold boundaryEdgeWeight
  rw [heq]
  exact hbound

/-! ## Section 3: Delaunay Face Physical-to-Oracle Theorem (`H_f` / `A_ij`) -/

/-- Physical face objective on any ordered triple of scaled vertices `(p0, p1, p2)` at
scale `U = upperRadius`: angle charges `∑ p_k θ_k`, unsigned normalized triangle area
`|orient p0 p1 p2| / (2 U²)`, squared half-edges `∑ l_k |e_k|² / (4 U²)`, and linear
half-edges `∑ m_k |e_k| / (2 U)` (edge `k` opposite vertex `k`). -/
def physicalTriangleWeight (sp : FaceSpec) (p0 p1 p2 : Point) : ℝ :=
  let t0 := angle (vsub p1 p0) (vsub p2 p0)
  let t1 := angle (vsub p2 p1) (vsub p0 p1)
  let t2 := angle (vsub p0 p2) (vsub p1 p2)
  let area := |orient p0 p1 p2| / (2 * upperRadius ^ 2)
  let e0Sq := sqDist p1 p2 / (4 * upperRadius ^ 2)
  let e1Sq := sqDist p2 p0 / (4 * upperRadius ^ 2)
  let e2Sq := sqDist p0 p1 / (4 * upperRadius ^ 2)
  let e0Len := length (vsub p1 p2) / (2 * upperRadius)
  let e1Len := length (vsub p2 p0) / (2 * upperRadius)
  let e2Len := length (vsub p0 p1) / (2 * upperRadius)
  ((sp.p0 : ℝ) * t0 + (sp.p1 : ℝ) * t1 + (sp.p2 : ℝ) * t2) +
    (area + (sp.l0 : ℝ) * e0Sq + (sp.l1 : ℝ) * e1Sq + (sp.l2 : ℝ) * e2Sq) +
    ((sp.m0 : ℝ) * e0Len + (sp.m1 : ℝ) * e1Len + (sp.m2 : ℝ) * e2Len)

/-- Physical face objective on an actual Voronoi face `f: D.Face` in its canonical
positive vertex order `(t.a, t.b, t.c)` of `positiveTriangle f`. -/
def physicalFaceWeight {n : ℕ} {R : ℝ} (sp : FaceSpec)
    (D : RadialStrictVoronoiCover n R) (f : D.Face) : ℝ :=
  let t := positiveTriangle f
  physicalTriangleWeight sp (scaledCenter D t.a) (scaledCenter D t.b) (scaledCenter D t.c)

/-- Exact angle-gauge shift identity for `c_k (2 θ_k - π)` terms when `θ_0 + θ_1 + θ_2 = π`. -/
theorem face_angle_gauge_shift {p0 p1 p2 c0 c1 c2 t0 t1 t2 : ℝ}
    (hsum : t0 + t1 + t2 = Real.pi) :
    (p0 * t0 + p1 * t1 + p2 * t2) +
      (c0 * (2 * t0 - Real.pi) + c1 * (2 * t1 - Real.pi) + c2 * (2 * t2 - Real.pi)) =
    (p0 + c0 - c1 - c2) * t0 + (p1 - c0 + c1 - c2) * t1 + (p2 - c0 - c1 + c2) * t2 := by
  rw [← hsum]; ring

/-- Symmetry predicate permitting `ordered = true` (`θ_0 ≤ θ_1 ≤ θ_2`) reduction. -/
def IsSymmetricFaceSpec (sp : FaceSpec) : Prop :=
  sp.p0 = sp.p1 ∧ sp.p1 = sp.p2 ∧
  sp.l0 = sp.l1 ∧ sp.l1 = sp.l2 ∧
  sp.m0 = sp.m1 ∧ sp.m1 = sp.m2

/-- Scaled circumradius of an actual Voronoi face `f: D.Face`, normalized by `upperRadius`. -/
def scaledFaceNormRadius {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (f : D.Face) : ℝ :=
  length (vsub (scaledWitness D f) (scaledCenter D (f.labels 0))) / upperRadius

theorem scaled_face_equidistance {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) {v : Fin D.m} (hv : v ∈ f.val) :
    sqDist (scaledCenter D v) (scaledWitness D f) =
      (length (vsub (scaledWitness D f) (scaledCenter D (f.labels 0)))) ^ 2 := by
  have h0 := D.witness_nearest f (f.labels_mem 0)
  have h1 := D.witness_nearest f hv
  have heq : sqDist (D.witness f) (D.center v) = sqDist (D.witness f) (D.center (f.labels 0)) :=
    le_antisymm (h1.2 (f.labels 0)) (h0.2 v)
  rw [length_sq, show sqNorm (vsub (scaledWitness D f) (scaledCenter D (f.labels 0))) =
      sqDist (scaledWitness D f) (scaledCenter D (f.labels 0)) from rfl, sqDist_swap]
  unfold scaledWitness scaledCenter
  rw [sqDist_smul, sqDist_smul, heq]

theorem scaled_face_normRadius_mem {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (f : D.Face) :
    0 ≤ scaledFaceNormRadius D f ∧ scaledFaceNormRadius D f < 1 :=
  ⟨div_nonneg (length_nonneg _) upperRadius_pos.le,
   lemma_B1_face_circumradius D hU f (f.labels_mem 0)⟩

theorem scaled_face_cross_ne {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {v0 v1 v2 : Fin D.m}
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2) :
    cross (vsub (scaledCenter D v1) (scaledCenter D v0))
      (vsub (scaledCenter D v2) (scaledCenter D v0)) ≠ 0 := by
  have hlam := (scaleFactor_pos_lt_one D.radius_nonneg hU).1
  have hsub1 : vsub (scaledCenter D v1) (scaledCenter D v0) =
      scaleFactor D.rho • vsub (D.center v1) (D.center v0) := by
    ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
  have hsub2 : vsub (scaledCenter D v2) (scaledCenter D v0) =
      scaleFactor D.rho • vsub (D.center v2) (D.center v0) := by
    ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
  rw [hsub1, hsub2, cross_smul]
  exact mul_ne_zero (pow_ne_zero 2 hlam.ne')
    (D.normalizedCover.no_three_collinear v0 v1 v2 h01 h12 h02)

/-- Exact inscribed triangle area & Law-of-Sines identities for any nondegenerate triangle
inscribed in a circle of radius `r ≥ 0` normalized by `U = upperRadius`. -/
theorem inscribed_triangle_area_and_edges {p0 p1 p2 o : Point} {r : ℝ}
    (hr : 0 ≤ r) (h0 : sqDist p0 o = r ^ 2) (h1 : sqDist p1 o = r ^ 2) (h2 : sqDist p2 o = r ^ 2)
    (hne : cross (vsub p1 p0) (vsub p2 p0) ≠ 0) :
    let ρ := r / upperRadius
    let t0 := angle (vsub p1 p0) (vsub p2 p0)
    let t1 := angle (vsub p2 p1) (vsub p0 p1)
    let t2 := angle (vsub p0 p2) (vsub p1 p2)
    length (vsub p1 p2) / (2 * upperRadius) = ρ * Real.sin t0 ∧
    length (vsub p2 p0) / (2 * upperRadius) = ρ * Real.sin t1 ∧
    length (vsub p0 p1) / (2 * upperRadius) = ρ * Real.sin t2 ∧
    |orient p0 p1 p2| / (2 * upperRadius ^ 2) = 2 * ρ ^ 2 * Real.sin t0 * Real.sin t1 * Real.sin t2 := by
  intro ρ t0 t1 t2
  have hu : 0 < upperRadius := upperRadius_pos
  have hne1 : cross (vsub p2 p1) (vsub p0 p1) ≠ 0 := by
    have he : cross (vsub p2 p1) (vsub p0 p1) = cross (vsub p1 p0) (vsub p2 p0) := by
      dsimp [cross, vsub]; ring
    rwa [he]
  have hne2 : cross (vsub p0 p2) (vsub p1 p2) ≠ 0 := by
    have he : cross (vsub p0 p2) (vsub p1 p2) = cross (vsub p1 p0) (vsub p2 p0) := by
      dsimp [cross, vsub]; ring
    rwa [he]
  have hs0 : length (vsub p1 p2) = 2 * r * Real.sin t0 := actual_sine hr h0 h1 h2 hne
  have hs1 : length (vsub p2 p0) = 2 * r * Real.sin t1 := actual_sine hr h1 h2 h0 hne1
  have hs2 : length (vsub p0 p1) = 2 * r * Real.sin t2 := actual_sine hr h2 h0 h1 hne2
  have he0 : length (vsub p1 p2) / (2 * upperRadius) = ρ * Real.sin t0 := by
    rw [hs0]; dsimp [ρ]; field_simp [hu.ne']
  have he1 : length (vsub p2 p0) / (2 * upperRadius) = ρ * Real.sin t1 := by
    rw [hs1]; dsimp [ρ]; field_simp [hu.ne']
  have he2 : length (vsub p0 p1) / (2 * upperRadius) = ρ * Real.sin t2 := by
    rw [hs2]; dsimp [ρ]; field_simp [hu.ne']
  have habs_cr : |cross (vsub p1 p0) (vsub p2 p0)| =
      length (vsub p1 p0) * length (vsub p2 p0) * Real.sin t0 := by
    by_cases hp : 0 ≤ cross (vsub p1 p0) (vsub p2 p0)
    · rw [abs_of_nonneg hp]; exact cross_eq_of_nonneg hp
    · rw [abs_of_neg (lt_of_not_ge hp), cross_eq_of_nonpos (le_of_not_ge hp), neg_neg]
  have harea : |orient p0 p1 p2| / (2 * upperRadius ^ 2) =
      2 * ρ ^ 2 * Real.sin t0 * Real.sin t1 * Real.sin t2 := by
    change |cross (vsub p1 p0) (vsub p2 p0)| / (2 * upperRadius ^ 2) = _
    rw [habs_cr, length_vsub_swap p1 p0, hs1, hs2]
    dsimp [ρ]; field_simp [hu.ne']
  exact ⟨he0, he1, he2, harea⟩

/-- Exact equality `physicalTriangleWeight sp p0 p1 p2 = FaceAndRadialOracle.faceObj sp ρ t0 t1 t2`
for any actual scaled Voronoi face `f: D.Face` and any vertex ordering `(v0, v1, v2)` of `f`. -/
theorem physicalTriangleWeight_eq_faceObj {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (sp : FaceSpec) (f : D.Face) {v0 v1 v2 : Fin D.m}
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (hv0 : v0 ∈ f.val) (hv1 : v1 ∈ f.val) (hv2 : v2 ∈ f.val) :
    let p0 := scaledCenter D v0
    let p1 := scaledCenter D v1
    let p2 := scaledCenter D v2
    let ρ := scaledFaceNormRadius D f
    let t0 := angle (vsub p1 p0) (vsub p2 p0)
    let t1 := angle (vsub p2 p1) (vsub p0 p1)
    let t2 := angle (vsub p0 p2) (vsub p1 p2)
    FaceDomain false ρ t0 t1 t2 ∧
    physicalTriangleWeight sp p0 p1 p2 = faceObj sp ρ t0 t1 t2 := by
  intro p0 p1 p2 ρ t0 t1 t2
  have hr_nn : 0 ≤ length (vsub (scaledWitness D f) (scaledCenter D (f.labels 0))) := length_nonneg _
  have hne := scaled_face_cross_ne D hU h01 h12 h02
  obtain ⟨he0, he1, he2, harea⟩ := inscribed_triangle_area_and_edges hr_nn
    (scaled_face_equidistance D f hv0) (scaled_face_equidistance D f hv1)
    (scaled_face_equidistance D f hv2) hne
  have hρ := scaled_face_normRadius_mem D hU f
  have hdom : FaceDomain false ρ t0 t1 t2 :=
    ⟨hρ.1, hρ.2.le, (angle_mem_Icc _ _).1, (angle_mem_Icc _ _).1, (angle_mem_Icc _ _).1,
     triangle_angle_sum hne, fun h => by cases h⟩
  have hsq_eq (a b : Point) : sqDist a b / (4 * upperRadius ^ 2) =
      (length (vsub a b) / (2 * upperRadius)) ^ 2 := by
    rw [div_pow, length_sq, show sqNorm (vsub a b) = sqDist a b from rfl]
    ring
  refine ⟨hdom, ?_⟩
  unfold physicalTriangleWeight faceObj faceLinC faceQuadA faceQuadB
  dsimp only [p0, p1, p2, ρ, t0, t1, t2, scaledFaceNormRadius]
  rw [hsq_eq, hsq_eq, hsq_eq, he0, he1, he2, harea]
  ring

/-- Exact equality `scaledFaceArea D f / U² = 2 ρ_f² sin θ_0 sin θ_1 sin θ_2`. -/
theorem scaledFaceArea_eq_two_rho_sq_sin_prod {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (f : D.Face) :
    let t := positiveTriangle f
    let p0 := scaledCenter D t.a
    let p1 := scaledCenter D t.b
    let p2 := scaledCenter D t.c
    scaledFaceArea D f / upperRadius ^ 2 =
      2 * scaledFaceNormRadius D f ^ 2 *
        Real.sin (angle (vsub p1 p0) (vsub p2 p0)) *
        Real.sin (angle (vsub p2 p1) (vsub p0 p1)) *
        Real.sin (angle (vsub p0 p2) (vsub p1 p2)) := by
  intro t p0 p1 p2
  have ht := positiveTriangle_valid D.normalizedCover f
  have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have hlam := (scaleFactor_pos_lt_one D.radius_nonneg hU).1
  have hpos_unsc := positiveTriangle_positive D.normalizedCover f
  have hpos_sc : 0 < orient p0 p1 p2 := by
    have hs1 : vsub p1 p0 = scaleFactor D.rho • vsub (D.center t.b) (D.center t.a) := by
      ext <;> dsimp [p0, p1, scaledCenter, vsub, Prod.smul_mk] <;> ring
    have hs2 : vsub p2 p0 = scaleFactor D.rho • vsub (D.center t.c) (D.center t.a) := by
      ext <;> dsimp [p0, p2, scaledCenter, vsub, Prod.smul_mk] <;> ring
    change 0 < cross (vsub p1 p0) (vsub p2 p0)
    rw [hs1, hs2, cross_smul]
    exact mul_pos (sq_pos_of_pos hlam) hpos_unsc
  have harea_eq : scaledFaceArea D f = |orient p0 p1 p2| / 2 := by
    unfold scaledFaceArea
    change (∑ e ∈ directedEdges t, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 = _
    simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [abs_of_pos hpos_sc]
    dsimp [orient, cross, vsub, p0, p1, p2]; ring
  rw [harea_eq, div_div]
  have hva : t.a ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hvb : t.b ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hvc : t.c ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  exact (inscribed_triangle_area_and_edges (length_nonneg _)
    (scaled_face_equidistance D f hva) (scaled_face_equidistance D f hvb)
    (scaled_face_equidistance D f hvc) (ne_of_gt hpos_sc)).2.2.2

/-- Sorting invariance for symmetric `FaceSpec`: any `FaceDomain false` point can be sorted
into `FaceDomain true` (`t0 ≤ t1 ≤ t2`) with identical `faceObj` value. -/
theorem exists_sorted_faceDomain {sp : FaceSpec} (hsym : IsSymmetricFaceSpec sp)
    {ρ a b c : ℝ} (hdom : FaceDomain false ρ a b c) :
    ∃ t0 t1 t2 : ℝ, FaceDomain true ρ t0 t1 t2 ∧ faceObj sp ρ t0 t1 t2 = faceObj sp ρ a b c := by
  rcases hdom with ⟨hρ0, hρ1, ha, hb, hc, hsum, _⟩
  rcases hsym with ⟨hp01, hp12, hl01, hl12, hm01, hm12⟩
  have hperm (x y z : ℝ) (h1 : x + y + z = a + b + c)
      (h2 : Real.sin x * Real.sin y * Real.sin z = Real.sin a * Real.sin b * Real.sin c)
      (h3 : Real.sin x ^ 2 + Real.sin y ^ 2 + Real.sin z ^ 2 =
        Real.sin a ^ 2 + Real.sin b ^ 2 + Real.sin c ^ 2)
      (h4 : Real.sin x + Real.sin y + Real.sin z = Real.sin a + Real.sin b + Real.sin c) :
      faceObj sp ρ x y z = faceObj sp ρ a b c := by
    unfold faceObj faceLinC faceQuadA faceQuadB
    rw [← hp12, ← hp01, ← hl12, ← hl01, ← hm12, ← hm01]
    have hcEq : (sp.p0 : ℝ) * x + (sp.p0 : ℝ) * y + (sp.p0 : ℝ) * z =
        (sp.p0 : ℝ) * a + (sp.p0 : ℝ) * b + (sp.p0 : ℝ) * c := by
      linear_combination (sp.p0 : ℝ) * h1
    have haEq : 2 * Real.sin x * Real.sin y * Real.sin z +
        (sp.l0 : ℝ) * Real.sin x ^ 2 + (sp.l0 : ℝ) * Real.sin y ^ 2 + (sp.l0 : ℝ) * Real.sin z ^ 2 =
        2 * Real.sin a * Real.sin b * Real.sin c +
        (sp.l0 : ℝ) * Real.sin a ^ 2 + (sp.l0 : ℝ) * Real.sin b ^ 2 + (sp.l0 : ℝ) * Real.sin c ^ 2 := by
      linear_combination 2 * h2 + (sp.l0 : ℝ) * h3
    have hbEq : (sp.m0 : ℝ) * Real.sin x + (sp.m0 : ℝ) * Real.sin y + (sp.m0 : ℝ) * Real.sin z =
        (sp.m0 : ℝ) * Real.sin a + (sp.m0 : ℝ) * Real.sin b + (sp.m0 : ℝ) * Real.sin c := by
      linear_combination (sp.m0 : ℝ) * h4
    rw [hcEq, haEq, hbEq]
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · exact ⟨a, b, c, ⟨hρ0, hρ1, ha, hb, hc, hsum, fun _ => ⟨hab, hbc⟩⟩, rfl⟩
  · exact ⟨a, b, c, ⟨hρ0, hρ1, ha, hb, hc, hsum, fun _ => ⟨hab, hbc⟩⟩, rfl⟩
  · exact ⟨a, c, b, ⟨hρ0, hρ1, ha, hc, hb, by linarith, fun _ => ⟨hac, hcb⟩⟩,
      hperm a c b (by ring) (by ring) (by ring) (by ring)⟩
  · exact ⟨c, a, b, ⟨hρ0, hρ1, hc, ha, hb, by linarith, fun _ => ⟨hca, hab⟩⟩,
      hperm c a b (by ring) (by ring) (by ring) (by ring)⟩
  · exact ⟨b, a, c, ⟨hρ0, hρ1, hb, ha, hc, by linarith, fun _ => ⟨hba, hac⟩⟩,
      hperm b a c (by ring) (by ring) (by ring) (by ring)⟩
  · exact ⟨b, c, a, ⟨hρ0, hρ1, hb, hc, ha, by linarith, fun _ => ⟨hbc, hca⟩⟩,
      hperm b c a (by ring) (by ring) (by ring) (by ring)⟩
  · exact ⟨c, b, a, ⟨hρ0, hρ1, hc, hb, ha, by linarith, fun _ => ⟨hcb, hba⟩⟩,
      hperm c b a (by ring) (by ring) (by ring) (by ring)⟩
  · exact ⟨c, b, a, ⟨hρ0, hρ1, hc, hb, ha, by linarith, fun _ => ⟨hcb, hba⟩⟩,
      hperm c b a (by ring) (by ring) (by ring) (by ring)⟩

/-- **Unconditional Delaunay Face Certification Transfer (Tree)**:
`FaceAndRadialOracle.checkFaceTree sp boundRaw t = true → physicalTriangleWeight sp ... ≤ boundRaw / S`. -/
theorem physicalTriangleWeight_le_of_checkTree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : FaceSpec} {boundRaw : Int} {t : BoxTree 2}
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (hcert : checkFaceTree sp boundRaw t = true)
    (f : D.Face) {v0 v1 v2 : Fin D.m}
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (hv0 : v0 ∈ f.val) (hv1 : v1 ∈ f.val) (hv2 : v2 ∈ f.val) :
    physicalTriangleWeight sp (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2) ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  obtain ⟨hdom, heq⟩ := physicalTriangleWeight_eq_faceObj D hU sp f h01 h12 h02 hv0 hv1 hv2
  rw [heq]
  cases ho : sp.ordered
  · exact checkFaceTree_sound hcert (ho.symm ▸ hdom)
  · rcases hord with hf | hsym
    · rw [ho] at hf; cases hf
    · obtain ⟨t0, t1, t2, hdomT, hvalEq⟩ := exists_sorted_faceDomain hsym hdom
      rw [← hvalEq]
      exact checkFaceTree_sound hcert (ho.symm ▸ hdomT)

/-- **Unconditional Delaunay Face Certification Transfer (Adaptive)**:
`FaceAndRadialOracle.autoCheckFace sp boundRaw depth = true → physicalTriangleWeight sp ... ≤ boundRaw / S`. -/
theorem physicalTriangleWeight_le_of_autoCheck {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : FaceSpec} {boundRaw : Int} {depth : Nat}
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (hcert : autoCheckFace sp boundRaw depth = true)
    (f : D.Face) {v0 v1 v2 : Fin D.m}
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (hv0 : v0 ∈ f.val) (hv1 : v1 ∈ f.val) (hv2 : v2 ∈ f.val) :
    physicalTriangleWeight sp (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2) ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  obtain ⟨hdom, heq⟩ := physicalTriangleWeight_eq_faceObj D hU sp f h01 h12 h02 hv0 hv1 hv2
  rw [heq]
  cases ho : sp.ordered
  · exact autoCheckFace_sound hcert (ho.symm ▸ hdom)
  · rcases hord with hf | hsym
    · rw [ho] at hf; cases hf
    · obtain ⟨t0, t1, t2, hdomT, hvalEq⟩ := exists_sorted_faceDomain hsym hdom
      rw [← hvalEq]
      exact autoCheckFace_sound hcert (ho.symm ▸ hdomT)

/-- Canonical `positiveTriangle f` wrapper for `physicalFaceWeight` (Tree). -/
theorem physicalFaceWeight_le_of_checkTree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : FaceSpec} {boundRaw : Int} {t : BoxTree 2}
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (hcert : checkFaceTree sp boundRaw t = true) (f : D.Face) :
    physicalFaceWeight sp D f ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have ht := positiveTriangle_valid D.normalizedCover f
  have hva : (positiveTriangle f).a ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hvb : (positiveTriangle f).b ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hvc : (positiveTriangle f).c ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  exact physicalTriangleWeight_le_of_checkTree D hU hord hcert f
    ht.1.1 ht.2.1.1 ht.2.2.1.symm hva hvb hvc

/-- Canonical `positiveTriangle f` wrapper for `physicalFaceWeight` (Adaptive). -/
theorem physicalFaceWeight_le_of_autoCheck {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {sp : FaceSpec} {boundRaw : Int} {depth : Nat}
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (hcert : autoCheckFace sp boundRaw depth = true) (f : D.Face) :
    physicalFaceWeight sp D f ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have ht := positiveTriangle_valid D.normalizedCover f
  have hva : (positiveTriangle f).a ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hvb : (positiveTriangle f).b ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hvc : (positiveTriangle f).c ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  exact physicalTriangleWeight_le_of_autoCheck D hU hord hcert f
    ht.1.1 ht.2.1.1 ht.2.2.1.symm hva hvb hvc

/-! ## Section 4: Virtual Leaf Triangle (`T_pad`, CCW & CW) & Eq. (8) Physical Bridge -/

/-- Orientation-intrinsic physical functional of the virtual leaf pad triangle `T_pad = (P, A, Q)`
at scale `U = upperRadius` (automatically using signed area `orient P A Q / (2 U²)` and CCW vs CW
signed angles `(θ, θ_A, θ_Q)` vs `(2π - θ, -θ_A, -θ_Q)`). -/
def physicalPadWeight (pP pA pD lxAD leAD lxD leD lxA leA : ℚ) (P A Q : Point) : ℝ :=
  let u := length (vsub A P) / (2 * upperRadius)
  let v := length (vsub Q P) / (2 * upperRadius)
  let w := length (vsub Q A) / (2 * upperRadius)
  let θ := angle (vsub A P) (vsub Q P)
  let θA := angle (vsub P A) (vsub Q A)
  let θD := Real.pi - θ - θA
  let area := orient P A Q / (2 * upperRadius ^ 2)
  let ang :=
    if 0 ≤ orient P A Q then
      (pP : ℝ) * θ + (pA : ℝ) * θA + (pD : ℝ) * θD
    else
      (pP : ℝ) * (2 * Real.pi - θ) + (pA : ℝ) * (-θA) + (pD : ℝ) * (-θD)
  let edges := ((lxAD : ℝ) * w ^ 2 + (leAD : ℝ) * w) +
    ((lxD : ℝ) * v ^ 2 + (leD : ℝ) * v) +
    ((lxA : ℝ) * u ^ 2 + (leA : ℝ) * u)
  (area + ang) + edges

/-- Exact Law-of-Cosines `PadDomain` and edge-length correspondence for any virtual leaf
triangle `(P, A, Q)` with `|A - P| ≤ 2 U` and `|Q - P| ≤ 2 U`. -/
theorem physical_pad_domain {P A Q : Point}
    (hPA : length (vsub A P) ≤ 2 * upperRadius)
    (hPQ : length (vsub Q P) ≤ 2 * upperRadius) :
    let u := length (vsub A P) / (2 * upperRadius)
    let v := length (vsub Q P) / (2 * upperRadius)
    let θ := angle (vsub A P) (vsub Q P)
    let θA := angle (vsub P A) (vsub Q A)
    sqDist A Q / (4 * upperRadius ^ 2) = chordSq u v θ ∧
    length (vsub Q A) / (2 * upperRadius) = Real.sqrt (chordSq u v θ) ∧
    PadDomain u v θ θA := by
  intro u v θ θA
  have hu : 0 < upperRadius := upperRadius_pos
  have h2u : 0 < 2 * upperRadius := by positivity
  let a := vsub A P
  let b := vsub Q P
  have hba : vsub Q A = vsub b a := by ext <;> dsimp [a, b, vsub] <;> ring
  have hsq_aq : sqDist A Q = sqDist a b := by dsimp [a, b, sqDist, vsub]; ring
  have hw2 : sqDist A Q / (4 * upperRadius ^ 2) = chordSq u v θ := by
    rw [hsq_aq, chordSq_eq_cos, sqDist_eq, ← length_sq a, ← length_sq b, gram a b]
    dsimp [u, v, θ, a, b]
    field_simp [hu.ne']
    ring
  have hw : length (vsub Q A) / (2 * upperRadius) = Real.sqrt (chordSq u v θ) := by
    rw [← hw2]
    unfold length
    have hsn : sqNorm (vsub Q A) = sqDist A Q := by dsimp [sqNorm, vsub, sqDist]; ring
    rw [hsn, show 4 * upperRadius ^ 2 = (2 * upperRadius) ^ 2 by ring,
      Real.sqrt_div (by dsimp [sqDist]; positivity), Real.sqrt_sq h2u.le]
  have hu0 : 0 ≤ u := div_nonneg (length_nonneg _) h2u.le
  have hu1 : u ≤ 1 := (div_le_one h2u).mpr hPA
  have hv0 : 0 ≤ v := div_nonneg (length_nonneg _) h2u.le
  have hv1 : v ≤ 1 := (div_le_one h2u).mpr hPQ
  have hθA_eq : 0 < chordSq u v θ → θA = geomEtaI u v θ := by
    intro hch_pos
    have hsq_ab_pos : 0 < sqDist a b := by
      have h1 : 0 < sqDist A Q / (4 * upperRadius ^ 2) := hw2.symm ▸ hch_pos
      rw [← hsq_aq]
      exact (div_pos_iff_of_pos_right (by positivity)).mp h1
    by_cases ha0 : length a = 0
    · have ha_eq : a = (0, 0) := by
        have hsq := length_sq a
        rw [ha0] at hsq
        apply Prod.ext <;> dsimp [sqNorm] at hsq <;> nlinarith
      have hPA_eq : P = A := by
        apply Prod.ext
        · have := congrArg Prod.fst ha_eq; dsimp [a, vsub] at this; linarith
        · have := congrArg Prod.snd ha_eq; dsimp [a, vsub] at this; linarith
      have hu_zero : u = 0 := by dsimp [u, a]; rw [ha0, zero_div]
      have hθ_zero : θ = Real.pi / 2 := by
        change angle a b = Real.pi / 2
        rw [ha_eq]
        unfold angle; simp [dot, length, sqNorm]
      have hθA_val : θA = Real.pi / 2 := by
        dsimp [θA]; rw [hPA_eq]
        unfold angle; simp [vsub, dot, length, sqNorm]
      rw [hθA_val, hu_zero, hθ_zero]
      unfold geomEtaI
      rw [dxI_eq_cos, Real.cos_pi_div_two]
      simp [Real.arccos_zero]
    · have ha_pos : 0 < length a := lt_of_le_of_ne (length_nonneg a) (Ne.symm ha0)
      have hlen0 : length (vsub P A) = length a := by
        unfold length; congr 1; dsimp [a, sqNorm, vsub]; ring
      have hdot : dot (vsub P A) (vsub Q A) = length a * (length a - length b * Real.cos θ) := by
        have h1 : dot (vsub P A) (vsub Q A) = sqNorm a - dot a b := by
          dsimp [a, b, dot, vsub, sqNorm]; ring
        rw [h1, ← length_sq a, gram a b]; ring
      have hr_pos : 0 < Real.sqrt (chordSq u v θ) := Real.sqrt_pos.mpr hch_pos
      have hlen_qa : length (vsub Q A) = 2 * upperRadius * Real.sqrt (chordSq u v θ) := by
        have := (div_eq_iff h2u.ne').mp hw; linarith
      unfold geomEtaI
      dsimp only [θA]
      unfold angle
      rw [hlen0, hlen_qa, hdot, dxI_eq_cos]
      congr 1
      dsimp only [u, v, a, b]
      dsimp only [a] at ha_pos
      field_simp [ha_pos.ne', hu.ne', hr_pos.ne']
  exact ⟨hw2, hw, hu0, hu1, hv0, hv1, (angle_mem_Icc _ _).1, (angle_mem_Icc _ _).2,
    (angle_mem_Icc _ _).1, (angle_mem_Icc _ _).2, hθA_eq⟩

/-- Exact match between `physicalPadWeight` and `FaceAndRadialOracle.padObj` in CCW (`0 ≤ orient`)
and CW (`orient ≤ 0`) orientations. -/
theorem physicalPadWeight_eq_padObj (pP pA pD lxAD leAD lxD leD lxA leA : ℚ) {P A Q : Point}
    (hPA : length (vsub A P) ≤ 2 * upperRadius)
    (hPQ : length (vsub Q P) ≤ 2 * upperRadius) :
    let u := length (vsub A P) / (2 * upperRadius)
    let v := length (vsub Q P) / (2 * upperRadius)
    let θ := angle (vsub A P) (vsub Q P)
    let θA := angle (vsub P A) (vsub Q A)
    let spCCW : PadSpec := ⟨pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, true⟩
    let spCW  : PadSpec := ⟨pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, false⟩
    (0 ≤ orient P A Q → physicalPadWeight pP pA pD lxAD leAD lxD leD lxA leA P A Q =
      padObj spCCW u v θ θA) ∧
    (orient P A Q < 0 → physicalPadWeight pP pA pD lxAD leAD lxD leD lxA leA P A Q =
      padObj spCW u v θ θA) := by
  intro u v θ θA spCCW spCW
  obtain ⟨hw2, hw, hdom⟩ := physical_pad_domain hPA hPQ
  have hu : 0 < upperRadius := upperRadius_pos
  have hch_nn : 0 ≤ chordSq u v θ := by
    have hu0 : 0 ≤ u := hdom.1
    have hv0 : 0 ≤ v := hdom.2.2.1
    unfold chordSq; positivity
  have hsq_w : (length (vsub Q A) / (2 * upperRadius)) ^ 2 = chordSq u v θ := by
    rw [hw, Real.sq_sqrt hch_nn]
  constructor
  · intro hor
    have hcr : orient P A Q / (2 * upperRadius ^ 2) = 2 * (u * v * Real.sin θ) := by
      change cross (vsub A P) (vsub Q P) / (2 * upperRadius ^ 2) = _
      rw [cross_eq_of_nonneg hor]
      dsimp [u, v, θ]; field_simp [hu.ne']
    unfold physicalPadWeight padObj
    simp only [hor, ↓reduceIte, spCCW]
    change (orient P A Q / (2 * upperRadius ^ 2) +
        ((pP : ℝ) * θ + (pA : ℝ) * θA + (pD : ℝ) * (Real.pi - θ - θA))) +
        (((lxAD : ℝ) * (length (vsub Q A) / (2 * upperRadius)) ^ 2 +
            (leAD : ℝ) * (length (vsub Q A) / (2 * upperRadius))) +
          ((lxD : ℝ) * v ^ 2 + (leD : ℝ) * v) +
          ((lxA : ℝ) * u ^ 2 + (leA : ℝ) * u)) = _
    rw [hcr, hsq_w, hw]
    ring
  · intro hor
    have hcr : orient P A Q / (2 * upperRadius ^ 2) = -2 * (u * v * Real.sin θ) := by
      change cross (vsub A P) (vsub Q P) / (2 * upperRadius ^ 2) = _
      rw [cross_eq_of_nonpos hor.le]
      dsimp [u, v, θ]; field_simp [hu.ne']
    unfold physicalPadWeight padObj
    simp only [not_le.mpr hor, Bool.false_eq_true, ↓reduceIte, spCW]
    change (orient P A Q / (2 * upperRadius ^ 2) +
        ((pP : ℝ) * (2 * Real.pi - θ) + (pA : ℝ) * (-θA) + (pD : ℝ) * (-(Real.pi - θ - θA)))) +
        (((lxAD : ℝ) * (length (vsub Q A) / (2 * upperRadius)) ^ 2 +
            (leAD : ℝ) * (length (vsub Q A) / (2 * upperRadius))) +
          ((lxD : ℝ) * v ^ 2 + (leD : ℝ) * v) +
          ((lxA : ℝ) * u ^ 2 + (leA : ℝ) * u)) = _
    rw [hcr, hsq_w, hw]
    ring

/-- **Unconditional `T_pad` Certification Transfer (CCW & CW, Tree)** directly on Voronoi-adjacent
scaled sites `(vP, vA, vD)` of `D`. -/
theorem physicalPadWeight_le_of_checkTree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {pP pA pD lxAD leAD lxD leD lxA leA : ℚ}
    {boundRaw : Int} {tCCW tCW : BoxTree 3}
    (hCCW : checkPadTree ⟨pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, true⟩ boundRaw tCCW = true)
    (hCW  : checkPadTree ⟨pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, false⟩ boundRaw tCW = true)
    {vP vA vD : Fin D.m}
    (hPA : VoronoiAdjacent D.center vP vA) (hPD : VoronoiAdjacent D.center vP vD) :
    physicalPadWeight pP pA pD lxAD leAD lxD leD lxA leA
      (scaledCenter D vP) (scaledCenter D vA) (scaledCenter D vD) ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  have hlPA := (scaled_voronoiAdjacent_length_lt D hU hPA).le
  have hlPD := (scaled_voronoiAdjacent_length_lt D hU hPD).le
  have hdom := (physical_pad_domain hlPA hlPD).2.2
  have heqs := physicalPadWeight_eq_padObj pP pA pD lxAD leAD lxD leD lxA leA hlPA hlPD
  by_cases hor : 0 ≤ orient (scaledCenter D vP) (scaledCenter D vA) (scaledCenter D vD)
  · rw [heqs.1 hor]; exact checkPadTree_sound hCCW hdom
  · rw [heqs.2 (lt_of_not_ge hor)]; exact checkPadTree_sound hCW hdom

/-- **Unconditional `T_pad` Certification Transfer (CCW & CW, Adaptive)**. -/
theorem physicalPadWeight_le_of_autoCheck {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {pP pA pD lxAD leAD lxD leD lxA leA : ℚ}
    {boundRaw : Int} {depth : Nat}
    (hCCW : autoCheckPad ⟨pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, true⟩ boundRaw depth = true)
    (hCW  : autoCheckPad ⟨pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, false⟩ boundRaw depth = true)
    {vP vA vD : Fin D.m}
    (hPA : VoronoiAdjacent D.center vP vA) (hPD : VoronoiAdjacent D.center vP vD) :
    physicalPadWeight pP pA pD lxAD leAD lxD leD lxA leA
      (scaledCenter D vP) (scaledCenter D vA) (scaledCenter D vD) ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  have hlPA := (scaled_voronoiAdjacent_length_lt D hU hPA).le
  have hlPD := (scaled_voronoiAdjacent_length_lt D hU hPD).le
  have hdom := (physical_pad_domain hlPA hlPD).2.2
  have heqs := physicalPadWeight_eq_padObj pP pA pD lxAD leAD lxD leD lxA leA hlPA hlPD
  by_cases hor : 0 ≤ orient (scaledCenter D vP) (scaledCenter D vA) (scaledCenter D vD)
  · rw [heqs.1 hor]; exact autoCheckPad_sound hCCW hdom
  · rw [heqs.2 (lt_of_not_ge hor)]; exact autoCheckPad_sound hCW hdom

/-- **Exact Degree-4 Leaf Replacement Shoelace & Angle Conservation Identity**:
replacing the 4 leaf faces `(P, A, X), (X, A, B), (X, B, Q), (X, Q, P)` and 2 boundary
sectors `(0, A, B), (0, B, Q)` by the single virtual triangle `T_pad = (P, A, Q)` and
virtual chord `C_leaf = (0, A, Q)` preserves the signed shoelace area identically (for
both convex/CCW and concave/CW `(P, A, Q)`), and `T_pad`'s signed angle sum is always `π`. -/
theorem leaf_pad_shoelace_replacement (P A B Q X : Point) (θ θA : ℝ) :
    ((orient P A X + orient X A B + orient X B Q + orient X Q P) / 2 -
      (cross A B + cross B Q) / 2 =
      orient P A Q / 2 - cross A Q / 2) ∧
    (θ + θA + (Real.pi - θ - θA) = Real.pi) ∧
    ((2 * Real.pi - θ) + (-θA) + (-(Real.pi - θ - θA)) = Real.pi) := by
  refine ⟨?_, by ring, by ring⟩
  dsimp [orient, cross, vsub]
  ring

/-! ### Eq. (8) Physical `sin²(d / 2)` Bridge (`CoordinateMVT.checkEq8Interval`) -/

/-- Exact normalized chord-distance identity in terms of `CoordinateMVT.sinHalfSq`. -/
theorem physical_sqDist_eq_sinHalfSq (p q : Point) :
    sqDist p q / upperRadius ^ 2 =
      (length p / upperRadius - length q / upperRadius) ^ 2 +
      4 * (length p / upperRadius) * (length q / upperRadius) * sinHalfSq (angle p q) := by
  rw [sqDist_div_U_sq_eq_chordSq]
  rfl

/-- Unit-direction chord identity `|dir(p) - dir(q)|² = 4 sin²(angle(p, q) / 2)`. -/
theorem unit_direction_sqDist_eq_four_sinHalfSq {p q : Point}
    (hp : 0 < length p) (hq : 0 < length q) :
    sqDist (direction p) (direction q) = 4 * sinHalfSq (angle p q) := by
  have hdp : sqNorm (direction p) = 1 := direction_unit hp
  have hdq : sqNorm (direction q) = 1 := direction_unit hq
  have hdot : dot (direction p) (direction q) = Real.cos (angle p q) := by
    have hg := gram p q
    have h1 : dot (direction p) (direction q) = dot p q / (length p * length q) := by
      dsimp [direction, Geometry.Basic.vsmul, dot]; field_simp [hp.ne', hq.ne']
    rw [h1, hg]; field_simp [hp.ne', hq.ne']
  rw [sqDist_eq, hdp, hdq, hdot, sinHalfSq_eq]
  ring

/-- **Physical Eq. (8) Transfer Theorem**:
`CoordinateMVT.checkEq8Interval` transfers directly to physical chord distances and
unit-direction chords of any pair `(p, q)` with `angle p q ∈ seg`. -/
theorem physical_eq8_of_checkInterval {aIv b0Iv cIv : FixedIv} {A B0 c : ℝ}
    (hA : aIv.Contains A) (hB0 : b0Iv.Contains B0) (hc : cIv.Contains c)
    {depth : Nat} {seg : Box1} (hcert : checkEq8Interval aIv b0Iv cIv depth seg = true)
    {p q : Point} (hseg : seg.Contains (angle p q)) :
    A * angle p q + B0 ≤ sinHalfSq (angle p q) ∧
    c ≤ sinHalfSq (angle p q) ∧
    (length p / upperRadius - length q / upperRadius) ^ 2 +
      4 * (length p / upperRadius) * (length q / upperRadius) * (A * angle p q + B0) ≤
      sqDist p q / upperRadius ^ 2 ∧
    4 * (length p / upperRadius) * (length q / upperRadius) * c ≤
      sqDist p q / upperRadius ^ 2 := by
  obtain ⟨haff, hclo⟩ := checkEq8Interval_sound hA hB0 hc depth seg hcert hseg
  have hmul_nn : 0 ≤ 4 * (length p / upperRadius) * (length q / upperRadius) := by
    have h1 : 0 ≤ length p / upperRadius := div_nonneg (length_nonneg p) upperRadius_pos.le
    have h2 : 0 ≤ length q / upperRadius := div_nonneg (length_nonneg q) upperRadius_pos.le
    positivity
  have hdist := physical_sqDist_eq_sinHalfSq p q
  refine ⟨haff, hclo, ?_, ?_⟩
  · rw [hdist]
    linarith [mul_le_mul_of_nonneg_left haff hmul_nn]
  · rw [hdist]
    have hsq : 0 ≤ (length p / upperRadius - length q / upperRadius) ^ 2 := sq_nonneg _
    linarith [mul_le_mul_of_nonneg_left hclo hmul_nn]

/-- Eq. (8) lower bound on any two scaled boundary owners of `D` using `M_0 < s'_i`. -/
theorem scaled_owners_eq8_of_checkInterval {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {aIv b0Iv cIv : FixedIv} {A B0 c : ℝ}
    (hA : aIv.Contains A) (hB0 : b0Iv.Contains B0) (hc : cIv.Contains c)
    {depth : Nat} {seg : Box1} (hcert : checkEq8Interval aIv b0Iv cIv depth seg = true)
    (k1 k2 : Fin D.B)
    (hseg : seg.Contains (angle (scaledCenter D (D.boundary.owner k1))
      (scaledCenter D (D.boundary.owner k2)))) :
    A * angle (scaledCenter D (D.boundary.owner k1)) (scaledCenter D (D.boundary.owner k2)) + B0 ≤
      sinHalfSq (angle (scaledCenter D (D.boundary.owner k1)) (scaledCenter D (D.boundary.owner k2))) ∧
    (0 ≤ c → 4 * M0 ^ 2 * c ≤
      sqDist (scaledCenter D (D.boundary.owner k1)) (scaledCenter D (D.boundary.owner k2)) /
        upperRadius ^ 2) := by
  have hres := physical_eq8_of_checkInterval hA hB0 hc hcert hseg
  refine ⟨hres.1, fun hc0 => ?_⟩
  have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  have hs1 := (lemma_B1_radial_band D hU k1).1
  have hs2 := (lemma_B1_radial_band D hU k2).1
  have hprod : M0 ^ 2 ≤ scaledNormRadius D (D.boundary.owner k1) *
      scaledNormRadius D (D.boundary.owner k2) := by
    nlinarith
  have h4 : 4 * M0 ^ 2 * c ≤
      4 * scaledNormRadius D (D.boundary.owner k1) *
        scaledNormRadius D (D.boundary.owner k2) * c := by
    nlinarith
  exact h4.trans hres.2.2.2

/-- Boundary-cycle summed Eq. (8) minorant: if every consecutive polar gap `scaledPolarGap D k`
lies in an Eq. (8)-certified interval `seg`, then `2π A + B · B0 ≤ ∑_k sin²(δ'_k / 2)`. -/
theorem scaled_boundary_cycle_eq8_sum {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {aIv b0Iv cIv : FixedIv} {A B0 c : ℝ}
    (hA : aIv.Contains A) (hB0 : b0Iv.Contains B0) (hc : cIv.Contains c)
    {depth : Nat} {seg : Box1} (hcert : checkEq8Interval aIv b0Iv cIv depth seg = true)
    (hseg : ∀ k : Fin D.B, seg.Contains (scaledPolarGap D k)) :
    2 * Real.pi * A + (D.B : ℝ) * B0 ≤ ∑ k : Fin D.B, sinHalfSq (scaledPolarGap D k) := by
  have hpt (k : Fin D.B) : A * scaledPolarGap D k + B0 ≤ sinHalfSq (scaledPolarGap D k) :=
    (checkEq8Interval_sound hA hB0 hc depth seg hcert (hseg k)).1
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, (lemma_B4_ccw_order D hU).2.2.2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-! ## Section 5: Pointwise Boundary-Owner Angle Conservation & Global Telescoping Identity -/

/-- Cyclic predecessor on `Fin D.B`, inverse to `D.boundary.next`. -/
def ownerPrev {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) : Fin D.B :=
  (finRotate D.B).symm k

theorem ownerNext_eq_finRotate {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    D.boundary.next k = finRotate D.B k := by
  apply Fin.ext
  simp only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,
    DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]

@[simp] theorem ownerNext_ownerPrev {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) : D.boundary.next (ownerPrev D k) = k := by
  rw [ownerNext_eq_finRotate]
  exact (finRotate D.B).apply_symm_apply k

@[simp] theorem ownerPrev_ownerNext {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) : ownerPrev D (D.boundary.next k) = k := by
  rw [ownerNext_eq_finRotate]
  exact (finRotate D.B).symm_apply_apply k

theorem sum_ownerNext {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (f : Fin D.B → ℝ) :
    (∑ k : Fin D.B, f (D.boundary.next k)) = ∑ k : Fin D.B, f k := by
  have heq : (fun k : Fin D.B => f (D.boundary.next k)) = (fun k => f (finRotate D.B k)) := by
    funext k; rw [ownerNext_eq_finRotate]
  rw [heq]
  exact Equiv.sum_comp (finRotate D.B) f

theorem sum_ownerPrev {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (f : Fin D.B → ℝ) :
    (∑ k : Fin D.B, f (ownerPrev D k)) = ∑ k : Fin D.B, f k :=
  Equiv.sum_comp (finRotate D.B).symm f

private theorem exists_polar_rep {u : Point} (hu : 0 < length u) :
    ∃ α : ℝ, u = polarPoint (length u) α := by
  let c : ℝ := u.1 / length u
  let s : ℝ := u.2 / length u
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hsq := length_sq u
    dsimp [c, s, sqNorm] at hsq ⊢
    field_simp [hu.ne']
    linarith
  have hc_lo : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc_hi : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hsin_arccos : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, ?_⟩
    apply Prod.ext
    · simp only [polarPoint, Real.cos_arccos hc_lo hc_hi]
      dsimp [c]; exact (mul_div_cancel₀ u.1 hu.ne').symm
    · simp only [polarPoint, hsin_arccos, abs_of_nonneg hs]
      dsimp [s]; exact (mul_div_cancel₀ u.2 hu.ne').symm
  · refine ⟨-Real.arccos c, ?_⟩
    apply Prod.ext
    · simp only [polarPoint, Real.cos_neg, Real.cos_arccos hc_lo hc_hi]
      dsimp [c]; exact (mul_div_cancel₀ u.1 hu.ne').symm
    · simp only [polarPoint, Real.sin_neg, hsin_arccos, abs_of_neg (lt_of_not_ge hs), neg_neg]
      dsimp [s]; exact (mul_div_cancel₀ u.2 hu.ne').symm

private theorem eq_zero_of_cos_eq_one_nonneg {x : ℝ}
    (hx0 : 0 ≤ x) (hhi : x < 2 * Real.pi) (hc : Real.cos x = 1) : x = 0 := by
  by_cases hpi : x ≤ Real.pi
  · have h := congrArg Real.arccos hc
    rwa [Real.arccos_cos hx0 hpi, Real.arccos_one] at h
  · have hpi' : Real.pi < x := lt_of_not_ge hpi
    have h2 : Real.cos (2 * Real.pi - x) = 1 := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; linarith
    have h := congrArg Real.arccos h2
    rw [Real.arccos_cos (by linarith) (by linarith), Real.arccos_one] at h
    linarith

private theorem eq_zero_of_cos_eq_one {x : ℝ}
    (hlo : -(2 * Real.pi) < x) (hhi : x < 2 * Real.pi) (hc : Real.cos x = 1) : x = 0 := by
  by_cases hx0 : 0 ≤ x
  · exact eq_zero_of_cos_eq_one_nonneg hx0 hhi hc
  · have hneg := eq_zero_of_cos_eq_one_nonneg (x := -x) (by linarith) (by linarith)
      (by rwa [Real.cos_neg])
    linarith

/-- Directed edge `(w, z)` of `positiveTriangle f` from `(z, v)` with third vertex `w`. -/
private theorem directed_edge_third_incoming {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r) (f : VoronoiFace c)
    {z v : Fin n} (hzv : (z, v) ∈ directedEdges (positiveTriangle f)) :
    ∃ w ∈ f.val, z ∈ f.val ∧ v ∈ f.val ∧ z ≠ v ∧ v ≠ w ∧ z ≠ w ∧
      (w, z) ∈ directedEdges (positiveTriangle f) ∧
      f.val = {z, v, w} ∧
      0 < cross (vsub (c v) (c z)) (vsub (c w) (c z)) := by
  let t := positiveTriangle f
  have hpos := positiveTriangle_positive h f
  have ht := positiveTriangle_valid h f
  have ha : t.a ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hb : t.b ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hc : t.c ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  change (z, v) ∈ directedEdges t at hzv
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hzv
  rcases hzv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨t.c, hc, ha, hb, ht.1.1, ht.2.1.1, ht.2.2.1.symm, by simp [directedEdges, t],
      face_vertices_of_three h f ht.1.1 ht.2.2.1.symm ht.2.1.1 ha hb hc, hpos⟩
  · refine ⟨t.a, ha, hb, hc, ht.2.1.1, ht.2.2.1, ht.1.1.symm, by simp [directedEdges, t],
      face_vertices_of_three h f ht.2.1.1 ht.1.1.symm ht.2.2.1 hb hc ha, ?_⟩
    change 0 < orient (c t.b) (c t.c) (c t.a)
    rw [orient_rotate]
    exact hpos
  · refine ⟨t.b, hb, hc, ha, ht.2.2.1, ht.1.1, ht.2.1.1.symm, by simp [directedEdges, t],
      face_vertices_of_three h f ht.2.2.1 ht.2.1.1.symm ht.1.1 hc ha hb, ?_⟩
    change 0 < orient (c t.c) (c t.a) (c t.b)
    rw [orient_rotate (c t.b) (c t.c) (c t.a), orient_rotate (c t.a) (c t.b) (c t.c)]
    exact hpos

/-- Finite CCW fan walk around boundary owner `O_k` from `O_{k+1}` to `O_{k-1}`:
terminates in pairwise-distinct incident faces whose positive angles transfer the
polar ray `O_{k+1} - O_k` directly to `O_{k-1} - O_k`. -/
private theorem boundary_fan_walk_aux {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    ∀ (rem : ℕ) (visited : Finset (IncidentFace D.center (D.boundary.owner k)))
      (v : Fin D.m) (f : D.Face),
      (Finset.univ \ visited).card ≤ rem →
      (D.boundary.owner k, v) ∈ directedEdges (positiveTriangle f) →
      (v = D.boundary.owner (D.boundary.next k) ∨
        ∃ h ∈ visited, (v, D.boundary.owner k) ∈ directedEdges (positiveTriangle h.val)) →
      (∀ g ∈ visited, g.val ≠ f) →
      (∀ g ∈ visited, ∀ u, (D.boundary.owner k, u) ∈ directedEdges (positiveTriangle g.val) →
        u = D.boundary.owner (D.boundary.next k) ∨
        ∃ h ∈ visited, (u, D.boundary.owner k) ∈ directedEdges (positiveTriangle h.val)) →
      ∃ S : Finset (IncidentFace D.center (D.boundary.owner k)),
        Disjoint S visited ∧
        0 < (∑ g ∈ S, faceAngle g) ∧
        ∀ α : ℝ,
          vsub (D.center v) (D.center (D.boundary.owner k)) =
            polarPoint (length (vsub (D.center v) (D.center (D.boundary.owner k)))) α →
          vsub (D.center (D.boundary.owner (ownerPrev D k))) (D.center (D.boundary.owner k)) =
            polarPoint (length (vsub (D.center (D.boundary.owner (ownerPrev D k)))
              (D.center (D.boundary.owner k)))) (α + ∑ g ∈ S, faceAngle g) := by
  let z := D.boundary.owner k
  let vStart := D.boundary.owner (D.boundary.next k)
  let vEnd := D.boundary.owner (ownerPrev D k)
  intro rem
  induction rem with
  | zero =>
    intro visited v f hcard hzv _ hnotvis _
    obtain ⟨_, _, hz, _, _, _, _, _, _, _⟩ := directed_edge_third_incoming D.normalizedCover f hzv
    have hf_in : (⟨f, hz⟩ : IncidentFace D.center z) ∈ Finset.univ \ visited :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hnotvis ⟨f, hz⟩ hm rfl⟩
    have hpos := Finset.card_pos.mpr ⟨(⟨f, hz⟩ : IncidentFace D.center z), hf_in⟩
    omega
  | succ m ih =>
    intro visited v f hcard hzv hv_src hnotvis hvis_inv
    obtain ⟨w, hw, hz, hv, hzv_ne, hvw_ne, hzw_ne, hwz_edge, hf_val, hcr⟩ :=
      directed_edge_third_incoming D.normalizedCover f hzv
    let fi : IncidentFace D.center z := ⟨f, hz⟩
    have hfi_not : fi ∉ visited := fun hm => hnotvis fi hm rfl
    have hang_f : faceAngle fi = angle (vsub (D.center v) (D.center z))
        (vsub (D.center w) (D.center z)) :=
      faceAngle_eq_of_vertices fi hzv_ne.symm hzw_ne.symm hvw_ne hf_val
    have hval_f : Geometry.Basic.SignedAngle.value (vsub (D.center v) (D.center z))
        (vsub (D.center w) (D.center z)) = faceAngle fi := by
      unfold Geometry.Basic.SignedAngle.value
      rw [ite_eq_left hcr.le, hang_f]
    have hlen_v : 0 < length (vsub (D.center v) (D.center z)) := (lengths_pos_of_cross_pos hcr).1
    have hang_pos : 0 < faceAngle fi := by
      rw [hang_f]; exact (angle_pos_lt_pi_of_cross_pos hcr).1
    by_cases hdone : w = vEnd
    · refine ⟨{fi}, Finset.disjoint_singleton_left.mpr hfi_not, by simpa using hang_pos, ?_⟩
      intro α hrep
      dsimp only [vEnd] at hdone
      rw [Finset.sum_singleton, ← hdone, ← hval_f]
      exact second_endpoint_phase hlen_v hrep
    · have hfb := full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
      have hwz_not_outer : (w, z) ∉ outerEdges D.boundary := by
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have hj1 : D.boundary.owner j = w := congrArg Prod.fst hj
        have hj2 : D.boundary.owner (D.boundary.next j) = z := congrArg Prod.snd hj
        have hjk : D.boundary.next j = k := D.boundary.owner_injective hj2
        have hjp : j = ownerPrev D k := by
          rw [← hjk, ownerPrev_ownerNext]
        exact hdone (hj1.symm.trans (congrArg D.boundary.owner hjp))
      have hwz_in_all : (w, z) ∈ (Finset.univ : Finset D.Face).biUnion
          (fun g => directedEdges (positiveTriangle g)) :=
        Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, hwz_edge⟩
      have hzw_in_all : (z, w) ∈ (Finset.univ : Finset D.Face).biUnion
          (fun g => directedEdges (positiveTriangle g)) := by
        by_contra hnot
        have hmem_bnd : (w, z) ∈ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges
            (Finset.univ : Finset D.Face) (fun g => directedEdges (positiveTriangle g)) :=
          Finset.mem_filter.mpr ⟨hwz_in_all, hnot⟩
        rw [hfb] at hmem_bnd
        exact hwz_not_outer hmem_bnd
      obtain ⟨f', _, hf'w⟩ := Finset.mem_biUnion.mp hzw_in_all
      let visited' : Finset (IncidentFace D.center z) := insert fi visited
      have hcard' : (Finset.univ \ visited').card ≤ m := by
        have hsub : Finset.univ \ visited' = (Finset.univ \ visited).erase fi := by
          ext x; simp [visited', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        have hmem_diff : fi ∈ Finset.univ \ visited := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hfi_not⟩
        rw [hsub, Finset.card_erase_of_mem hmem_diff]
        omega
      have hf'_not : ∀ g ∈ visited', g.val ≠ f' := by
        intro g hg heq
        rcases Finset.mem_insert.mp hg with rfl | hg_vis
        · have hv_eq_w := triangle_out_unique (positiveTriangle_valid D.normalizedCover f)
            hzv (heq.symm ▸ hf'w)
          exact hvw_ne hv_eq_w
        · have hgu : (z, w) ∈ directedEdges (positiveTriangle g.val) := heq ▸ hf'w
          rcases hvis_inv g hg_vis w hgu with hw_st | ⟨h, hh_vis, hh_in⟩
          · have hmem_out : (z, vStart) ∈ outerEdges D.boundary :=
              Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
            rw [← hfb] at hmem_out
            have hno_rev := (Finset.mem_filter.mp hmem_out).2
            have hrev : (z, vStart).swap ∈ directedEdges (positiveTriangle f) := by
              simpa [Prod.swap, hw_st, z, vStart] using hwz_edge
            exact hno_rev (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, hrev⟩)
          · have hfeq := directed_edge_unique D.normalizedCover h.val f (w, z) hh_in hwz_edge
            exact hnotvis h hh_vis hfeq
      have hvis_inv' : ∀ g ∈ visited', ∀ u,
          (z, u) ∈ directedEdges (positiveTriangle g.val) →
          u = vStart ∨ ∃ h ∈ visited', (u, z) ∈ directedEdges (positiveTriangle h.val) := by
        intro g hg u hgu
        rcases Finset.mem_insert.mp hg with rfl | hg_vis
        · have hu_eq : u = v :=
            triangle_out_unique (positiveTriangle_valid D.normalizedCover f) hgu hzv
          subst hu_eq
          rcases hv_src with hv1 | ⟨h, hh_vis, hh_in⟩
          · exact Or.inl hv1
          · exact Or.inr ⟨h, Finset.mem_insert_of_mem hh_vis, hh_in⟩
        · rcases hvis_inv g hg_vis u hgu with h1 | ⟨h, hh_vis, hh_in⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h, Finset.mem_insert_of_mem hh_vis, hh_in⟩
      obtain ⟨S', hdisj', hpos', hwalk'⟩ :=
        ih visited' w f' hcard' hf'w (Or.inr ⟨fi, Finset.mem_insert_self _ _, hwz_edge⟩)
          hf'_not hvis_inv'
      have hfi_not_S' : fi ∉ S' := fun hm =>
        Finset.disjoint_left.mp hdisj' hm (Finset.mem_insert_self _ _)
      have hdisj : Disjoint (insert fi S') visited := by
        rw [Finset.disjoint_insert_left]
        exact ⟨hfi_not, Finset.disjoint_of_subset_right (Finset.subset_insert fi visited) hdisj'⟩
      refine ⟨insert fi S', hdisj, ?_, ?_⟩
      · rw [Finset.sum_insert hfi_not_S']; linarith
      · intro α hrep
        rw [Finset.sum_insert hfi_not_S', ← add_assoc]
        have hrep_w : vsub (D.center w) (D.center z) =
            polarPoint (length (vsub (D.center w) (D.center z))) (α + faceAngle fi) := by
          rw [← hval_f]
          exact second_endpoint_phase hlen_v hrep
        exact hwalk' (α + faceAngle fi) hrep_w

/-- **Pointwise Boundary-Owner Lower Angle Bound**:
`starAngleLeft D k + starAngleRight D (ownerPrev D k) ≤ ∑_{f ∋ O_k} faceAngle f`. -/
private theorem boundary_owner_angle_sum_ge {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    starAngleLeft D k + starAngleRight D (ownerPrev D k) ≤
      ∑ f : IncidentFace D.center (D.boundary.owner k), faceAngle f := by
  let z := D.boundary.owner k
  let vStart := D.boundary.owner (D.boundary.next k)
  let vEnd := D.boundary.owner (ownerPrev D k)
  obtain ⟨f0, hf0⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half k
  obtain ⟨S, _, hS_pos, hwalk⟩ := boundary_fan_walk_aux D k
    (Finset.univ : Finset (IncidentFace D.center z)).card ∅ vStart f0
    (by simp [z]) hf0 (Or.inl rfl) (by simp) (by simp)
  set φ := ∑ g ∈ S, faceAngle g
  have hS_le_full : φ ≤ ∑ f : IncidentFace D.center z, faceAngle f :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun g _ _ => (angle_mem_Icc _ _).1)
  have hφ_le_2pi : φ ≤ 2 * Real.pi := hS_le_full.trans (angle_budget D.normalizedCover z)
  have hlam := (scaleFactor_pos_lt_one D.radius_nonneg hU).1
  have hB4 := lemma_B4_ccw_order D hU
  let uStart := vsub (D.center vStart) (D.center z)
  let uOrig := vsub (0, 0) (D.center z)
  let uEnd := vsub (D.center vEnd) (D.center z)
  have hcr1 : 0 < cross uStart uOrig := by
    have h := hB4.2.1 k
    rw [scaledCenter, scaledCenter, cross_smul] at h
    have h0 : 0 < cross (D.center z) (D.center vStart) :=
      (mul_pos_iff_of_pos_left (sq_pos_of_pos hlam)).mp h
    have hid : cross uStart uOrig = cross (D.center z) (D.center vStart) := by
      dsimp [uStart, uOrig, cross, vsub]; ring
    rwa [hid]
  have hcr2 : 0 < cross uOrig uEnd := by
    have h := hB4.2.1 (ownerPrev D k)
    rw [ownerNext_ownerPrev, scaledCenter, scaledCenter, cross_smul] at h
    have h0 : 0 < cross (D.center vEnd) (D.center z) :=
      (mul_pos_iff_of_pos_left (sq_pos_of_pos hlam)).mp h
    have hid : cross uOrig uEnd = cross (D.center vEnd) (D.center z) := by
      dsimp [uOrig, uEnd, cross, vsub]; ring
    rwa [hid]
  have hang1_eq : angle uStart uOrig = starAngleLeft D k := by
    rw [angle_symm]
    unfold starAngleLeft
    have hs1 : vsub (0, 0) (scaledCenter D z) = scaleFactor D.rho • uOrig := by
      ext <;> dsimp [uOrig, scaledCenter, vsub, Prod.smul_mk] <;> ring
    have hs2 : vsub (scaledCenter D vStart) (scaledCenter D z) = scaleFactor D.rho • uStart := by
      ext <;> dsimp [uStart, scaledCenter, vsub, Prod.smul_mk] <;> ring
    change angle uOrig uStart = angle (vsub (0, 0) (scaledCenter D z))
      (vsub (scaledCenter D vStart) (scaledCenter D z))
    rw [hs1, hs2, angle_smul_of_pos hlam]
  have hang2_eq : angle uOrig uEnd = starAngleRight D (ownerPrev D k) := by
    unfold starAngleRight
    rw [ownerNext_ownerPrev, angle_symm uOrig uEnd]
    have hs1 : vsub (0, 0) (scaledCenter D z) = scaleFactor D.rho • uOrig := by
      ext <;> dsimp [uOrig, scaledCenter, vsub, Prod.smul_mk] <;> ring
    have hs2 : vsub (scaledCenter D vEnd) (scaledCenter D z) = scaleFactor D.rho • uEnd := by
      ext <;> dsimp [uEnd, scaledCenter, vsub, Prod.smul_mk] <;> ring
    change angle uEnd uOrig = angle (vsub (scaledCenter D vEnd) (scaledCenter D z))
      (vsub (0, 0) (scaledCenter D z))
    rw [hs1, hs2, angle_smul_of_pos hlam]
  have hη1_mem := angle_pos_lt_pi_of_cross_pos hcr1
  have hη2_mem := angle_pos_lt_pi_of_cross_pos hcr2
  set ψ := starAngleLeft D k + starAngleRight D (ownerPrev D k)
  have hψ_pos : 0 < ψ := by dsimp [ψ]; linarith
  have hψ_lt_2pi : ψ < 2 * Real.pi := by dsimp [ψ]; linarith
  have huStart_pos : 0 < length uStart := (lengths_pos_of_cross_pos hcr1).1
  have huOrig_pos : 0 < length uOrig := (lengths_pos_of_cross_pos hcr1).2
  have huEnd_pos : 0 < length uEnd := (lengths_pos_of_cross_pos hcr2).2
  obtain ⟨α, hα⟩ := exists_polar_rep huStart_pos
  have hpath1 : uEnd = polarPoint (length uEnd) (α + φ) := hwalk α hα
  have hstep1 : uOrig = polarPoint (length uOrig) (α + starAngleLeft D k) := by
    have hval1 : Geometry.Basic.SignedAngle.value uStart uOrig = starAngleLeft D k := by
      unfold Geometry.Basic.SignedAngle.value; rw [ite_eq_left hcr1.le, hang1_eq]
    rw [← hval1]
    exact second_endpoint_phase huStart_pos hα
  have hpath2 : uEnd = polarPoint (length uEnd) (α + ψ) := by
    have hval2 : Geometry.Basic.SignedAngle.value uOrig uEnd = starAngleRight D (ownerPrev D k) := by
      unfold Geometry.Basic.SignedAngle.value; rw [ite_eq_left hcr2.le, hang2_eq]
    have h := second_endpoint_phase (q := uEnd) huOrig_pos hstep1
    rw [hval2, add_assoc] at h
    exact h
  have hcos_eq : Real.cos (α + φ) = Real.cos (α + ψ) := by
    have h1 := congrArg Prod.fst (hpath1.symm.trans hpath2)
    dsimp [polarPoint] at h1
    exact mul_left_cancel₀ huEnd_pos.ne' h1
  have hsin_eq : Real.sin (α + φ) = Real.sin (α + ψ) := by
    have h1 := congrArg Prod.snd (hpath1.symm.trans hpath2)
    dsimp [polarPoint] at h1
    exact mul_left_cancel₀ huEnd_pos.ne' h1
  have hcos_diff : Real.cos (φ - ψ) = 1 := by
    have hsub : φ - ψ = (α + φ) - (α + ψ) := by ring
    rw [hsub, Real.cos_sub, hcos_eq, hsin_eq]
    linarith [Real.sin_sq_add_cos_sq (α + ψ)]
  have hφ_eq_ψ : φ = ψ := by
    have h0 := eq_zero_of_cos_eq_one (x := φ - ψ) (by linarith) (by linarith) hcos_diff
    linarith
  linarith

/-- Indicator of the interior face angle of `f` at site `v` (`0` if `v ∉ f.val`). -/
def faceVertexAngle {n : ℕ} {c : Fin n → Point} (f : VoronoiFace c) (v : Fin n) : ℝ :=
  if hv : v ∈ f.val then faceAngle ⟨f, hv⟩ else 0

theorem sum_faceVertexAngle_over_faces {n : ℕ} {c : Fin n → Point} (v : Fin n) :
    (∑ f : VoronoiFace c, faceVertexAngle f v) = ∑ f : IncidentFace c v, faceAngle f := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun f : VoronoiFace c => v ∈ f.val)]
  have hzero : (∑ f : {f : VoronoiFace c // ¬ v ∈ f.val}, faceVertexAngle f.val v) = 0 :=
    Finset.sum_eq_zero fun f _ => by simp [faceVertexAngle, f.property]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun f _ => by simp [faceVertexAngle, f.property]

theorem sum_faceVertexAngle_over_vertices {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (p : Fin D.m → ℝ) (f : D.Face) :
    let t := positiveTriangle f
    (∑ v : Fin D.m, p v * faceVertexAngle f v) =
      p t.a * angle (vsub (D.center t.b) (D.center t.a)) (vsub (D.center t.c) (D.center t.a)) +
      p t.b * angle (vsub (D.center t.c) (D.center t.b)) (vsub (D.center t.a) (D.center t.b)) +
      p t.c * angle (vsub (D.center t.a) (D.center t.c)) (vsub (D.center t.b) (D.center t.c)) := by
  intro t
  have ht := positiveTriangle_valid D.normalizedCover f
  have hab : t.a ≠ t.b := ht.1.1
  have hbc : t.b ≠ t.c := ht.2.1.1
  have hca : t.c ≠ t.a := ht.2.2.1
  have hval : f.val = {t.a, t.b, t.c} := (positiveTriangle_vertices f).symm
  have hva : t.a ∈ f.val := by rw [hval]; simp
  have hvb : t.b ∈ f.val := by rw [hval]; simp
  have hvc : t.c ∈ f.val := by rw [hval]; simp
  have hsub : (∑ v : Fin D.m, p v * faceVertexAngle f v) =
      ∑ v ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)), p v * faceVertexAngle f v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
    rw [← hval] at hv
    simp [faceVertexAngle, hv]
  rw [hsub]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, hbc, hca.symm,
    or_self, not_false_eq_true, Finset.sum_singleton]
  have ha : faceVertexAngle f t.a =
      angle (vsub (D.center t.b) (D.center t.a)) (vsub (D.center t.c) (D.center t.a)) := by
    simp only [faceVertexAngle, hva, ↓reduceDIte]
    exact faceAngle_eq_of_vertices ⟨f, hva⟩ hab.symm hca hbc hval
  have hb : faceVertexAngle f t.b =
      angle (vsub (D.center t.c) (D.center t.b)) (vsub (D.center t.a) (D.center t.b)) := by
    simp only [faceVertexAngle, hvb, ↓reduceDIte]
    exact faceAngle_eq_of_vertices ⟨f, hvb⟩ hbc.symm hab hca (by rw [hval]; ext x; simp; tauto)
  have hc : faceVertexAngle f t.c =
      angle (vsub (D.center t.a) (D.center t.c)) (vsub (D.center t.b) (D.center t.c)) := by
    simp only [faceVertexAngle, hvc, ↓reduceDIte]
    exact faceAngle_eq_of_vertices ⟨f, hvc⟩ hca.symm hbc hab (by rw [hval]; ext x; simp; tauto)
  rw [ha, hb, hc]; ring

/-- **Exact Pointwise Boundary-Owner Angle Conservation Theorem**:
at EVERY boundary owner `O_k` of `D`, the sum of incident Voronoi face angles
equals `starAngleLeft D k + starAngleRight D (ownerPrev D k)`. -/
theorem boundary_owner_angle_sum {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    (∑ f : IncidentFace D.center (D.boundary.owner k), faceAngle f) =
      starAngleLeft D k + starAngleRight D (ownerPrev D k) := by
  -- Total sum of all face angles = |F| * π = (2m - B - 2) * π
  have hface_sum : (∑ f : D.Face, ∑ v : Fin D.m, faceVertexAngle f v) =
      (D.faces.card : ℝ) * Real.pi := by
    have heach (f : D.Face) : (∑ v : Fin D.m, faceVertexAngle f v) = Real.pi := by
      have h := sum_faceVertexAngle_over_vertices D (fun _ => 1) f
      simp only [one_mul] at h
      rw [h]
      exact triangle_angle_sum (ne_of_gt (positiveTriangle_positive D.normalizedCover f))
    calc
      (∑ f : D.Face, ∑ v : Fin D.m, faceVertexAngle f v) = ∑ _f : D.Face, Real.pi :=
        Finset.sum_congr rfl fun f _ => heach f
      _ = (Fintype.card D.Face : ℝ) * Real.pi := by simp
      _ = (D.faces.card : ℝ) * Real.pi := by
        congr 1; exact_mod_cast (Fintype.card_coe D.faces)
  -- Swap double sum and split into interiorSites + boundaryOwners
  have hswap : (∑ f : D.Face, ∑ v : Fin D.m, faceVertexAngle f v) =
      (∑ v ∈ D.interiorSites, ∑ f : IncidentFace D.center v, faceAngle f) +
      (∑ k' : Fin D.B, ∑ f : IncidentFace D.center (D.boundary.owner k'), faceAngle f) := by
    rw [Finset.sum_comm]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin D.m))
      (fun v => v ∈ D.interiorSites) (fun v => ∑ f : D.Face, faceVertexAngle f v)).symm
    rw [hpart]
    have hfilt1 : Finset.univ.filter (fun v : Fin D.m => v ∈ D.interiorSites) = D.interiorSites := by
      ext v; simp
    have hfilt2 : Finset.univ.filter (fun v : Fin D.m => v ∉ D.interiorSites) =
        Finset.univ.image D.boundary.owner := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interiorSites_iff, not_not,
        Finset.mem_image]
      exact D.boundary.owner_range v
    rw [hfilt1, hfilt2, Finset.sum_image (fun i _ j _ hij => D.boundary.owner_injective hij)]
    congr 1
    · exact Finset.sum_congr rfl fun v _ => sum_faceVertexAngle_over_faces v
    · exact Finset.sum_congr rfl fun k' _ => sum_faceVertexAngle_over_faces (D.boundary.owner k')
  have hint_sum : (∑ v ∈ D.interiorSites, ∑ f : IncidentFace D.center v, faceAngle f) =
      (D.interiorSites.card : ℝ) * (2 * Real.pi) := by
    calc
      _ = ∑ _v ∈ D.interiorSites, (2 * Real.pi) :=
        Finset.sum_congr rfl fun v hv =>
          angle_sum_eq_two_pi D.normalizedCover ((mem_interiorSites_iff D v).mp hv)
      _ = (D.interiorSites.card : ℝ) * (2 * Real.pi) := by simp
  have hbi := Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D
  have heuler := face_count_euler D
  have hcard_eq : (D.faces.card : ℝ) - 2 * (D.interiorSites.card : ℝ) = (D.B : ℝ) - 2 := by
    have hnat : D.faces.card + 2 + D.B = 2 * (D.B + D.interiorSites.card) := by omega
    have hR : (D.faces.card : ℝ) + 2 + (D.B : ℝ) = 2 * ((D.B : ℝ) + (D.interiorSites.card : ℝ)) := by
      exact_mod_cast hnat
    linarith
  have hbnd_sum : (∑ k' : Fin D.B, ∑ f : IncidentFace D.center (D.boundary.owner k'), faceAngle f) =
      ((D.B : ℝ) - 2) * Real.pi := by
    rw [hswap, hint_sum] at hface_sum
    have : ((D.faces.card : ℝ) - 2 * (D.interiorSites.card : ℝ)) * Real.pi =
        ((D.B : ℝ) - 2) * Real.pi := by rw [hcard_eq]
    linarith
  have hstar_sum : (∑ k' : Fin D.B, (starAngleLeft D k' + starAngleRight D (ownerPrev D k'))) =
      ((D.B : ℝ) - 2) * Real.pi := by
    rw [Finset.sum_add_distrib, sum_ownerPrev D (starAngleRight D), ← Finset.sum_add_distrib]
    exact lemma_B5_total_star_angle_sum D hU
  have heq_all := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin D.B)))
    (fun k' _ => boundary_owner_angle_sum_ge D hU k')).mp (hstar_sum.trans hbnd_sum.symm)
  exact (heq_all k (Finset.mem_univ k)).symm

/-! ### Global Dual Assignment & Exact Global Telescoping Conservation Identity -/

/-- A balanced dual weight assignment on a prepared Voronoi cover `D`:
- global polar multiplier `L`,
- vertex angle prices `p: Fin D.m → ℝ`,
- antisymmetric directed edge fluxes `lx, le: Fin D.m × Fin D.m → ℝ`,
- boundary-owner radial potentials `phi1, phi2: Fin D.m → ℝ`,
- boundary-edge footprint-excess weights `wL, wR: Fin D.B → ℝ`. -/
structure GlobalDualWeights {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) where
  L : ℝ
  p : Fin D.m → ℝ
  lx : Fin D.m × Fin D.m → ℝ
  lx_antisymm : ∀ e, lx e.swap = -lx e
  le : Fin D.m × Fin D.m → ℝ
  le_antisymm : ∀ e, le e.swap = -le e
  phi1 : Fin D.m → ℝ
  phi2 : Fin D.m → ℝ
  wL : Fin D.B → ℝ
  wR : Fin D.B → ℝ

/-- Face contribution of `W: GlobalDualWeights D` on an actual face `f: D.Face`:
equals `physicalFaceWeight` whenever `sp` carries `(W.p, W.lx, W.le)` on `positiveTriangle f`. -/
def dualFaceWeight {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (W : GlobalDualWeights D) (f : D.Face) : ℝ :=
  (∑ v : Fin D.m, W.p v * faceVertexAngle f v) +
  scaledFaceArea D f / upperRadius ^ 2 +
  (∑ e ∈ directedEdges (positiveTriangle f),
    (W.lx e * (sqDist (scaledCenter D e.1) (scaledCenter D e.2) / (4 * upperRadius ^ 2)) +
      W.le e * (length (vsub (scaledCenter D e.2) (scaledCenter D e.1)) / (2 * upperRadius))))

/-- Boundary-edge contribution of `W: GlobalDualWeights D` on consecutive owner edge `k`:
equals `boundaryEdgeWeight` whenever `sp` carries `W`'s parameters on `(O_k, O_{k+1})`. -/
def dualBoundaryWeight {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (W : GlobalDualWeights D) (k : Fin D.B) : ℝ :=
  let i := D.boundary.owner k
  let j := D.boundary.owner (D.boundary.next k)
  let si := scaledNormRadius D i
  let sj := scaledNormRadius D j
  let area := scaledSectorArea D k / upperRadius ^ 2
  let ang := W.L * scaledPolarGap D k - W.p i * starAngleLeft D k - W.p j * starAngleRight D k
  let edge := W.lx (i, j) * (sqDist (scaledCenter D i) (scaledCenter D j) / (4 * upperRadius ^ 2)) +
    W.le (i, j) * (length (vsub (scaledCenter D j) (scaledCenter D i)) / (2 * upperRadius))
  let phiI := W.phi1 i * si + W.phi2 i * si ^ 2
  let phiJ := W.phi1 j * sj + W.phi2 j * sj ^ 2
  let psiI := W.wL k * (scaledFootprintHalfAngle D i - alphaMax Q0)
  let psiJ := W.wR k * (scaledFootprintHalfAngle D j - alphaMax Q0)
  ((ang - area - edge) + (phiI - phiJ)) + (psiI + psiJ)

/-- Exact identification of `dualFaceWeight W f` with `physicalFaceWeight sp D f`. -/
theorem dualFaceWeight_eq_physicalFaceWeight {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (hU : D.rho < upperRadius) (W : GlobalDualWeights D) (f : D.Face) (sp : FaceSpec)
    (hp0 : (sp.p0 : ℝ) = W.p (positiveTriangle f).a)
    (hp1 : (sp.p1 : ℝ) = W.p (positiveTriangle f).b)
    (hp2 : (sp.p2 : ℝ) = W.p (positiveTriangle f).c)
    (hl0 : (sp.l0 : ℝ) = W.lx ((positiveTriangle f).b, (positiveTriangle f).c))
    (hl1 : (sp.l1 : ℝ) = W.lx ((positiveTriangle f).c, (positiveTriangle f).a))
    (hl2 : (sp.l2 : ℝ) = W.lx ((positiveTriangle f).a, (positiveTriangle f).b))
    (hm0 : (sp.m0 : ℝ) = W.le ((positiveTriangle f).b, (positiveTriangle f).c))
    (hm1 : (sp.m1 : ℝ) = W.le ((positiveTriangle f).c, (positiveTriangle f).a))
    (hm2 : (sp.m2 : ℝ) = W.le ((positiveTriangle f).a, (positiveTriangle f).b)) :
    dualFaceWeight W f = physicalFaceWeight sp D f := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have hlam := (scaleFactor_pos_lt_one D.radius_nonneg hU).1
  have hang_scale (x y z : Fin D.m) :
      angle (vsub (D.center y) (D.center x)) (vsub (D.center z) (D.center x)) =
      angle (vsub (scaledCenter D y) (scaledCenter D x))
        (vsub (scaledCenter D z) (scaledCenter D x)) := by
    have hs1 : vsub (scaledCenter D y) (scaledCenter D x) =
        scaleFactor D.rho • vsub (D.center y) (D.center x) := by
      ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
    have hs2 : vsub (scaledCenter D z) (scaledCenter D x) =
        scaleFactor D.rho • vsub (D.center z) (D.center x) := by
      ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
    rw [hs1, hs2, angle_smul_of_pos hlam]
  have hpos_sc : 0 < orient (scaledCenter D t.a) (scaledCenter D t.b) (scaledCenter D t.c) := by
    have hs1 : vsub (scaledCenter D t.b) (scaledCenter D t.a) =
        scaleFactor D.rho • vsub (D.center t.b) (D.center t.a) := by
      ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
    have hs2 : vsub (scaledCenter D t.c) (scaledCenter D t.a) =
        scaleFactor D.rho • vsub (D.center t.c) (D.center t.a) := by
      ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
    change 0 < cross (vsub (scaledCenter D t.b) (scaledCenter D t.a))
      (vsub (scaledCenter D t.c) (scaledCenter D t.a))
    rw [hs1, hs2, cross_smul]
    exact mul_pos (sq_pos_of_pos hlam) (positiveTriangle_positive D.normalizedCover f)
  have harea : scaledFaceArea D f / upperRadius ^ 2 =
      |orient (scaledCenter D t.a) (scaledCenter D t.b) (scaledCenter D t.c)| /
        (2 * upperRadius ^ 2) := by
    unfold scaledFaceArea
    change (∑ e ∈ directedEdges t, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 /
        upperRadius ^ 2 = _
    simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [abs_of_pos hpos_sc]
    dsimp [orient, cross, vsub]; ring
  unfold dualFaceWeight physicalFaceWeight physicalTriangleWeight
  rw [sum_faceVertexAngle_over_vertices D W.p f, harea]
  change (W.p t.a * angle (vsub (D.center t.b) (D.center t.a)) (vsub (D.center t.c) (D.center t.a)) +
      W.p t.b * angle (vsub (D.center t.c) (D.center t.b)) (vsub (D.center t.a) (D.center t.b)) +
      W.p t.c * angle (vsub (D.center t.a) (D.center t.c)) (vsub (D.center t.b) (D.center t.c))) +
    |orient (scaledCenter D t.a) (scaledCenter D t.b) (scaledCenter D t.c)| / (2 * upperRadius ^ 2) +
    (∑ e ∈ directedEdges t,
      (W.lx e * (sqDist (scaledCenter D e.1) (scaledCenter D e.2) / (4 * upperRadius ^ 2)) +
        W.le e * (length (vsub (scaledCenter D e.2) (scaledCenter D e.1)) / (2 * upperRadius)))) = _
  simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
  rw [hang_scale t.a t.b t.c, hang_scale t.b t.c t.a, hang_scale t.c t.a t.b,
    length_vsub_swap (scaledCenter D t.c) (scaledCenter D t.b),
    length_vsub_swap (scaledCenter D t.a) (scaledCenter D t.c),
    length_vsub_swap (scaledCenter D t.b) (scaledCenter D t.a),
    hp0, hp1, hp2, hl0, hl1, hl2, hm0, hm1, hm2]
  dsimp only [t]
  ring

/-- Exact identification of `dualBoundaryWeight W k` with `boundaryEdgeWeight sp D k (next k)`. -/
theorem dualBoundaryWeight_eq_boundaryEdgeWeight {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (W : GlobalDualWeights D) (k : Fin D.B) (sp : BoundarySpec)
    (hL : (sp.L : ℝ) = W.L)
    (hpi : (sp.pi : ℝ) = W.p (D.boundary.owner k))
    (hpj : (sp.pj : ℝ) = W.p (D.boundary.owner (D.boundary.next k)))
    (hlx : (sp.lx : ℝ) = W.lx (D.boundary.owner k, D.boundary.owner (D.boundary.next k)))
    (hle : (sp.le : ℝ) = W.le (D.boundary.owner k, D.boundary.owner (D.boundary.next k)))
    (hp1i : (sp.p1i : ℝ) = W.phi1 (D.boundary.owner k))
    (hp1j : (sp.p1j : ℝ) = W.phi1 (D.boundary.owner (D.boundary.next k)))
    (hp2i : (sp.p2i : ℝ) = W.phi2 (D.boundary.owner k))
    (hp2j : (sp.p2j : ℝ) = W.phi2 (D.boundary.owner (D.boundary.next k)))
    (hwi : (sp.wi : ℝ) = W.wL k) (hwj : (sp.wj : ℝ) = W.wR k) :
    dualBoundaryWeight W k = boundaryEdgeWeight sp D k (D.boundary.next k) := by
  unfold dualBoundaryWeight boundaryEdgeWeight physicalBoundaryWeight
  rw [scaledSectorArea_eq_half_cross, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2),
    alphaMax_Q0_eq, hL, hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j, hwi, hwj]
  rfl

/-- **Master Global Telescoping Conservation Identity on Scaled `D'`**:
combines `FixedScaleBridge` B4–B6, `VoronoiPositiveStar.angle_sum_eq_two_pi`,
`boundary_owner_angle_sum`, and `FiniteBoundaryIntegral.sum_faces_eq_boundary` to
prove exact cancellation of area, boundary-owner angles, interior & boundary edge
fluxes, and owner radial potentials. -/
theorem global_telescoping_conservation {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (W : GlobalDualWeights D) :
    (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) =
      2 * Real.pi * W.L +
      2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) +
      ∑ k : Fin D.B, (W.wL k + W.wR (ownerPrev D k)) *
        (scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0) := by
  -- 1. Area telescoping (B5)
  have hArea : (∑ f : D.Face, scaledFaceArea D f / upperRadius ^ 2) -
      (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) = 0 := by
    rw [← Finset.sum_div, ← Finset.sum_div, lemma_B5_area_telescoping D, sub_self]
  -- 2. Polar gap sum (B4)
  have hPolar : (∑ k : Fin D.B, W.L * scaledPolarGap D k) = 2 * Real.pi * W.L := by
    rw [← Finset.mul_sum, (lemma_B4_ccw_order D hU).2.2.2]; ring
  -- 3. Vertex angle conservation (interior `2π` + boundary owner exact cancellation)
  have hAng : (∑ f : D.Face, ∑ v : Fin D.m, W.p v * faceVertexAngle f v) -
      (∑ k : Fin D.B, (W.p (D.boundary.owner k) * starAngleLeft D k +
        W.p (D.boundary.owner (D.boundary.next k)) * starAngleRight D k)) =
      2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) := by
    rw [Finset.sum_comm]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin D.m))
      (fun v => v ∈ D.interiorSites)
      (fun v => ∑ f : D.Face, W.p v * faceVertexAngle f v)).symm
    rw [hpart]
    have hfilt1 : Finset.univ.filter (fun v : Fin D.m => v ∈ D.interiorSites) = D.interiorSites := by
      ext v; simp
    have hfilt2 : Finset.univ.filter (fun v : Fin D.m => v ∉ D.interiorSites) =
        Finset.univ.image D.boundary.owner := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interiorSites_iff, not_not,
        Finset.mem_image]
      exact D.boundary.owner_range v
    rw [hfilt1, hfilt2, Finset.sum_image (fun i _ j _ hij => D.boundary.owner_injective hij)]
    have hInt : (∑ v ∈ D.interiorSites, ∑ f : D.Face, W.p v * faceVertexAngle f v) =
        2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.mul_sum, sum_faceVertexAngle_over_faces v,
        angle_sum_eq_two_pi D.normalizedCover ((mem_interiorSites_iff D v).mp hv)]
      ring
    have hBnd : (∑ k : Fin D.B, ∑ f : D.Face, W.p (D.boundary.owner k) * faceVertexAngle f (D.boundary.owner k)) =
        ∑ k : Fin D.B, (W.p (D.boundary.owner k) * starAngleLeft D k +
          W.p (D.boundary.owner (D.boundary.next k)) * starAngleRight D k) := by
      have h1 : (∑ k : Fin D.B, ∑ f : D.Face, W.p (D.boundary.owner k) * faceVertexAngle f (D.boundary.owner k)) =
          (∑ k : Fin D.B, W.p (D.boundary.owner k) * starAngleLeft D k) +
          (∑ k : Fin D.B, W.p (D.boundary.owner k) * starAngleRight D (ownerPrev D k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, sum_faceVertexAngle_over_faces, boundary_owner_angle_sum D hU k, mul_add]
      have h2 : (∑ k : Fin D.B, W.p (D.boundary.owner k) * starAngleRight D (ownerPrev D k)) =
          ∑ k : Fin D.B, W.p (D.boundary.owner (D.boundary.next k)) * starAngleRight D k := by
        rw [← sum_ownerNext D (fun k => W.p (D.boundary.owner k) * starAngleRight D (ownerPrev D k))]
        refine Finset.sum_congr rfl fun k _ => by rw [ownerPrev_ownerNext]
      rw [h1, h2, Finset.sum_add_distrib]
    rw [hInt, hBnd]; ring
  -- 4. Edge flux cancellation (antisymmetric `lx`, `le` over all faces vs outer boundary)
  let flux : Fin D.m × Fin D.m → ℝ := fun e =>
    W.lx e * (sqDist (scaledCenter D e.1) (scaledCenter D e.2) / (4 * upperRadius ^ 2)) +
    W.le e * (length (vsub (scaledCenter D e.2) (scaledCenter D e.1)) / (2 * upperRadius))
  have hflux_anti : ∀ e : Fin D.m × Fin D.m, flux e.swap = -flux e := by
    intro e
    dsimp [flux, Prod.swap]
    have hlx := W.lx_antisymm e
    have hle := W.le_antisymm e
    dsimp [Prod.swap] at hlx hle
    rw [hlx, hle, sqDist_swap, length_vsub_swap]
    ring
  have hEdge : (∑ f : D.Face, ∑ e ∈ directedEdges (positiveTriangle f), flux e) -
      (∑ k : Fin D.B, flux (D.boundary.owner k, D.boundary.owner (D.boundary.next k))) = 0 := by
    have hsum := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
      (Finset.univ : Finset D.Face) (fun f => directedEdges (positiveTriangle f)) flux
      (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
      (fun e _ => by rw [hflux_anti e]; ring)
    rw [(diagram_faces D).1] at hsum
    have hcyc : ∑ e ∈ outerEdges D.boundary, flux e =
        ∑ k : Fin D.B, flux (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) := by
      rw [outerEdges, Finset.sum_image]
      intro i _ j _ he
      exact D.boundary.owner_injective (congrArg Prod.fst he)
    rw [hcyc] at hsum
    linarith
  -- 5. Radial owner potential telescoping around `Fin D.B`
  let phi : Fin D.m → ℝ := fun v =>
    W.phi1 v * scaledNormRadius D v + W.phi2 v * scaledNormRadius D v ^ 2
  have hPhi : (∑ k : Fin D.B, (phi (D.boundary.owner k) -
      phi (D.boundary.owner (D.boundary.next k)))) = 0 := by
    rw [Finset.sum_sub_distrib, sum_ownerNext D (fun k => phi (D.boundary.owner k)), sub_self]
  -- 6. Footprint excess regrouping
  have hPsi : (∑ k : Fin D.B, (W.wL k * (scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0) +
      W.wR k * (scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next k)) - alphaMax Q0))) =
      ∑ k : Fin D.B, (W.wL k + W.wR (ownerPrev D k)) *
        (scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0) := by
    rw [Finset.sum_add_distrib]
    have hR : (∑ k : Fin D.B, W.wR k * (scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next k)) - alphaMax Q0)) =
        ∑ k : Fin D.B, W.wR (ownerPrev D k) * (scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0) := by
      rw [← sum_ownerPrev D (fun k => W.wR k * (scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next k)) - alphaMax Q0))]
      refine Finset.sum_congr rfl fun k _ => by rw [ownerNext_ownerPrev]
    rw [hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- Combine all six terms
  have hF_split : (∑ f : D.Face, dualFaceWeight W f) =
      (∑ f : D.Face, ∑ v : Fin D.m, W.p v * faceVertexAngle f v) +
      (∑ f : D.Face, scaledFaceArea D f / upperRadius ^ 2) +
      (∑ f : D.Face, ∑ e ∈ directedEdges (positiveTriangle f), flux e) := by
    unfold dualFaceWeight
    simp only [Finset.sum_add_distrib, flux]
  have hB_split : (∑ k : Fin D.B, dualBoundaryWeight W k) =
      (∑ k : Fin D.B, W.L * scaledPolarGap D k) -
      (∑ k : Fin D.B, (W.p (D.boundary.owner k) * starAngleLeft D k +
        W.p (D.boundary.owner (D.boundary.next k)) * starAngleRight D k)) -
      (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) -
      (∑ k : Fin D.B, flux (D.boundary.owner k, D.boundary.owner (D.boundary.next k))) +
      (∑ k : Fin D.B, (phi (D.boundary.owner k) - phi (D.boundary.owner (D.boundary.next k)))) +
      (∑ k : Fin D.B, (W.wL k * (scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0) +
        W.wR k * (scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next k)) - alphaMax Q0))) := by
    unfold dualBoundaryWeight
    have hpt (k : Fin D.B) :
        ((W.L * scaledPolarGap D k - W.p (D.boundary.owner k) * starAngleLeft D k -
            W.p (D.boundary.owner (D.boundary.next k)) * starAngleRight D k -
            scaledSectorArea D k / upperRadius ^ 2 -
            flux (D.boundary.owner k, D.boundary.owner (D.boundary.next k))) +
          (phi (D.boundary.owner k) - phi (D.boundary.owner (D.boundary.next k)))) +
        (W.wL k * (scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0) +
          W.wR k * (scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next k)) - alphaMax Q0)) =
        (W.L * scaledPolarGap D k -
          (W.p (D.boundary.owner k) * starAngleLeft D k +
            W.p (D.boundary.owner (D.boundary.next k)) * starAngleRight D k) -
          scaledSectorArea D k / upperRadius ^ 2 -
          flux (D.boundary.owner k, D.boundary.owner (D.boundary.next k))) +
          (phi (D.boundary.owner k) - phi (D.boundary.owner (D.boundary.next k))) +
          (W.wL k * (scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0) +
            W.wR k * (scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next k)) - alphaMax Q0)) := by
      ring
    simp only [flux, phi] at hpt ⊢
    rw [Finset.sum_congr rfl fun k _ => hpt k]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hF_split, hB_split]
  linarith [hArea, hPolar, hAng, hEdge, hPhi, hPsi]

/-- **Balanced Zero-Total Conservation Corollary**: when `wL k + wR (ownerPrev D k) = 0`,
the shifted face + boundary sum equals `0` identically. -/
theorem global_telescoping_zero_of_balanced {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (W : GlobalDualWeights D)
    (hbal : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) = 0) :
    (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) = 0 := by
  have h := global_telescoping_conservation D hU W
  have hzero : (∑ k : Fin D.B, (W.wL k + W.wR (ownerPrev D k)) *
      (scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0)) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hbal k, zero_mul]
  linarith

/-- **Nonnegative Footprint-Excess Conservation Corollary**: when `wL k + wR (ownerPrev D k) ≤ 0`,
since `β'_k ≤ α_0`, the shifted face + boundary sum is `≥ 0` physically. -/
theorem global_telescoping_nonneg {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0) :
    0 ≤ (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) := by
  have h := global_telescoping_conservation D hU W
  have hnn : 0 ≤ ∑ k : Fin D.B, (W.wL k + W.wR (ownerPrev D k)) *
      (scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0) := by
    refine Finset.sum_nonneg fun k _ => ?_
    exact mul_nonneg_of_nonpos_of_nonpos (hpsi k)
      (sub_nonpos.mpr (scaledFootprintHalfAngle_mem D hU k).2)
  linarith

/-- **Euler-Count Conservation Identity**: combines `global_telescoping_conservation` with
`GraphTopology.face_count_euler` (`|F| = 2m - B - 2`) and `site_decomposition` (`m = B + K + d`). -/
theorem global_telescoping_euler_budget {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (W : GlobalDualWeights D) (cFace cBnd : ℝ)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0) :
    ((D.B : ℝ) + 2 * (shellCount D : ℝ) + 2 * (deepCount D : ℝ) - 2) * cFace +
      (D.B : ℝ) * cBnd + 2 * Real.pi * W.L +
      2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) ≤
    (∑ f : D.Face, (dualFaceWeight W f + cFace)) +
      (∑ k : Fin D.B, (dualBoundaryWeight W k + cBnd)) := by
  have hnn := global_telescoping_nonneg D hU W hpsi
  have hf_euler := face_count_euler D
  have hsd := site_decomposition D
  have hcard : (Fintype.card D.Face : ℝ) =
      (D.B : ℝ) + 2 * (shellCount D : ℝ) + 2 * (deepCount D : ℝ) - 2 := by
    have hnat : D.faces.card + 2 = D.B + 2 * shellCount D + 2 * deepCount D := by omega
    have hR : (D.faces.card : ℝ) + 2 =
        (D.B : ℝ) + 2 * (shellCount D : ℝ) + 2 * (deepCount D : ℝ) := by exact_mod_cast hnat
    have hfc : Fintype.card D.Face = D.faces.card := Fintype.card_coe D.faces
    rw [hfc]; linarith
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fin]
  rw [hcard]
  linarith

/-- **Master Global K2-Certified Contradiction Theorem**:
on ANY `D: RadialStrictVoronoiCover n R` with `D.rho < upperRadius`, if every actual face
is upper-bounded by a certified `FaceAndRadialOracle.checkFaceTree` certificate and every
boundary edge is upper-bounded by a certified `BoundaryOracle.checkBoundaryTree` certificate
whose total strictly beats `2π L + 2π ∑_{v ∈ interior} p(v)`, then `False`. -/
theorem global_k2_contradiction_of_certified_bounds {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0)
    (faceSpec : D.Face → FaceSpec) (faceBound : D.Face → Int) (faceTree : D.Face → BoxTree 2)
    (hFaceOrd : ∀ f : D.Face, (faceSpec f).ordered = false ∨ IsSymmetricFaceSpec (faceSpec f))
    (hFaceEq : ∀ f : D.Face, dualFaceWeight W f = physicalFaceWeight (faceSpec f) D f)
    (hFaceCert : ∀ f : D.Face, checkFaceTree (faceSpec f) (faceBound f) (faceTree f) = true)
    (bndSpec : Fin D.B → BoundarySpec) (bndBound : Fin D.B → Int) (bndTree : Fin D.B → BoxTree 3)
    (hBndQ : ∀ k : Fin D.B, AtScaleU30 (bndSpec k))
    (hBndL : ∀ k : Fin D.B, (4 : ℝ) ≤ ((bndSpec k).lMaxSq : ℝ))
    (hBndEq : ∀ k : Fin D.B, dualBoundaryWeight W k = boundaryEdgeWeight (bndSpec k) D k (D.boundary.next k))
    (hBndCert : ∀ k : Fin D.B, checkBoundaryTree (bndSpec k) (bndBound k) (bndTree k) = true)
    (hNeg : (∑ f : D.Face, (faceBound f : ℝ) / (S : ℝ)) +
      (∑ k : Fin D.B, (bndBound k : ℝ) / (S : ℝ)) <
      2 * Real.pi * W.L + 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v)) :
    False := by
  have hFaceLe : (∑ f : D.Face, dualFaceWeight W f) ≤
      ∑ f : D.Face, (faceBound f : ℝ) / (S : ℝ) := by
    refine Finset.sum_le_sum fun f _ => ?_
    rw [hFaceEq f]
    exact physicalFaceWeight_le_of_checkTree D hU (hFaceOrd f) (hFaceCert f) f
  have hBndLe : (∑ k : Fin D.B, dualBoundaryWeight W k) ≤
      ∑ k : Fin D.B, (bndBound k : ℝ) / (S : ℝ) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hBndEq k]
    exact ordinary_boundary_le_of_checkTree D hU (hBndQ k) (hBndL k) (hBndCert k) k
  have hPhys := global_telescoping_nonneg D hU W hpsi
  linarith

/-- **Subfamily Excision Conservation Identity** (for excised complexes with cut-chords
`D_cut`, `C_e2`, `C_leaf` and virtual leaf pads `T_pad`):
for ANY face subfamily `S: Finset D.Face`, normalized face areas, antisymmetric edge fluxes
`(W.lx, W.le)`, and vertex radial potentials telescope identically to `actualDirectedBoundary S`. -/
theorem subfamily_telescoping_conservation {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (S : Finset D.Face) (W : GlobalDualWeights D) :
    let flux : Fin D.m × Fin D.m → ℝ := fun e =>
      W.lx e * (sqDist (scaledCenter D e.1) (scaledCenter D e.2) / (4 * upperRadius ^ 2)) +
      W.le e * (length (vsub (scaledCenter D e.2) (scaledCenter D e.1)) / (2 * upperRadius))
    let phi : Fin D.m → ℝ := fun v =>
      W.phi1 v * scaledNormRadius D v + W.phi2 v * scaledNormRadius D v ^ 2
    ((∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) =
      ∑ e ∈ actualDirectedBoundary S, cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) ∧
    ((∑ f ∈ S, ∑ e ∈ directedEdges (positiveTriangle f), flux e) =
      ∑ e ∈ actualDirectedBoundary S, flux e) ∧
    ((∑ e ∈ actualDirectedBoundary S, (phi e.1 - phi e.2)) = 0) := by
  intro flux phi
  have hposEdges (f : D.Face) : directedEdges (positiveTriangle f) = f.positiveEdges := by
    unfold directedEdges positiveTriangle VoronoiFace.positiveEdges
      VoronoiFace.positiveSecond VoronoiFace.positiveThird VoronoiFace.originalOrientation orient
    split_ifs <;> rfl
  have hArea : (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) =
      ∑ e ∈ actualDirectedBoundary S, cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2) := by
    let wt : Fin D.m × Fin D.m → ℝ := fun e =>
      cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)
    have hwt : ∀ e, wt e.swap = -wt e := fun e => by dsimp [wt, cross, Prod.swap]; ring
    have htel := lemma_B5_subfamily_telescoping D S wt hwt
    rw [htel]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← hposEdges f]
    unfold scaledFaceArea
    rw [div_div, Finset.sum_div]
  have hflux_anti : ∀ e : Fin D.m × Fin D.m, flux e.swap = -flux e := fun e => by
    dsimp [flux, Prod.swap]
    have hlx := W.lx_antisymm e
    have hle := W.le_antisymm e
    dsimp [Prod.swap] at hlx hle
    rw [hlx, hle, sqDist_swap, length_vsub_swap]
    ring
  have hFlux : (∑ f ∈ S, ∑ e ∈ directedEdges (positiveTriangle f), flux e) =
      ∑ e ∈ actualDirectedBoundary S, flux e := by
    have htel := lemma_B5_subfamily_telescoping D S flux hflux_anti
    rw [htel]
    exact Finset.sum_congr rfl fun f _ => by rw [hposEdges f]
  have hPhi : (∑ e ∈ actualDirectedBoundary S, (phi e.1 - phi e.2)) = 0 := by
    have htel := lemma_B6_potential_telescoping D S phi
    have hneg : (∑ e ∈ actualDirectedBoundary S, (phi e.1 - phi e.2)) =
        -(∑ e ∈ actualDirectedBoundary S, (phi e.2 - phi e.1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [hneg, htel, neg_zero]
  exact ⟨hArea, hFlux, hPhi⟩

/-! ### Specialized Corollaries on `D: RadialStrictVoronoiCover 30 radius` -/

theorem n30_ordinary_boundary_le_of_checkTree (D : RadialStrictVoronoiCover 30 radius)
    {sp : BoundarySpec} {boundRaw : Int} {t : BoxTree 3}
    (hQ : AtScaleU30 sp) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
    (hcert : checkBoundaryTree sp boundRaw t = true) (k : Fin D.B) :
    boundaryEdgeWeight sp D k (D.boundary.next k) ≤ (boundRaw : ℝ) / (S : ℝ) :=
  ordinary_boundary_le_of_checkTree D (rho_lt_upperRadius D) hQ hlmax hcert k

theorem n30_physicalFaceWeight_le_of_checkTree (D : RadialStrictVoronoiCover 30 radius)
    {sp : FaceSpec} {boundRaw : Int} {t : BoxTree 2}
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (hcert : checkFaceTree sp boundRaw t = true) (f : D.Face) :
    physicalFaceWeight sp D f ≤ (boundRaw : ℝ) / (S : ℝ) :=
  physicalFaceWeight_le_of_checkTree D (rho_lt_upperRadius D) hord hcert f

theorem n30_physicalPadWeight_le_of_checkTree (D : RadialStrictVoronoiCover 30 radius)
    {pP pA pD lxAD leAD lxD leD lxA leA : ℚ} {boundRaw : Int} {tCCW tCW : BoxTree 3}
    (hCCW : checkPadTree ⟨pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, true⟩ boundRaw tCCW = true)
    (hCW  : checkPadTree ⟨pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, false⟩ boundRaw tCW = true)
    {vP vA vD : Fin D.m}
    (hPA : VoronoiAdjacent D.center vP vA) (hPD : VoronoiAdjacent D.center vP vD) :
    physicalPadWeight pP pA pD lxAD leAD lxD leD lxA leA
      (scaledCenter D vP) (scaledCenter D vA) (scaledCenter D vD) ≤
      (boundRaw : ℝ) / (S : ℝ) :=
  physicalPadWeight_le_of_checkTree D (rho_lt_upperRadius D) hCCW hCW hPA hPD

theorem n30_global_k2_contradiction (D : RadialStrictVoronoiCover 30 radius)
    (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0)
    (faceSpec : D.Face → FaceSpec) (faceBound : D.Face → Int) (faceTree : D.Face → BoxTree 2)
    (hFaceOrd : ∀ f : D.Face, (faceSpec f).ordered = false ∨ IsSymmetricFaceSpec (faceSpec f))
    (hFaceEq : ∀ f : D.Face, dualFaceWeight W f = physicalFaceWeight (faceSpec f) D f)
    (hFaceCert : ∀ f : D.Face, checkFaceTree (faceSpec f) (faceBound f) (faceTree f) = true)
    (bndSpec : Fin D.B → BoundarySpec) (bndBound : Fin D.B → Int) (bndTree : Fin D.B → BoxTree 3)
    (hBndQ : ∀ k : Fin D.B, AtScaleU30 (bndSpec k))
    (hBndL : ∀ k : Fin D.B, (4 : ℝ) ≤ ((bndSpec k).lMaxSq : ℝ))
    (hBndEq : ∀ k : Fin D.B, dualBoundaryWeight W k = boundaryEdgeWeight (bndSpec k) D k (D.boundary.next k))
    (hBndCert : ∀ k : Fin D.B, checkBoundaryTree (bndSpec k) (bndBound k) (bndTree k) = true)
    (hNeg : (∑ f : D.Face, (faceBound f : ℝ) / (S : ℝ)) +
      (∑ k : Fin D.B, (bndBound k : ℝ) / (S : ℝ)) <
      2 * Real.pi * W.L + 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v)) :
    False :=
  global_k2_contradiction_of_certified_bounds D (rho_lt_upperRadius D) W hpsi
    faceSpec faceBound faceTree hFaceOrd hFaceEq hFaceCert
    bndSpec bndBound bndTree hBndQ hBndL hBndEq hBndCert hNeg

/-- End-to-end non-vacuous physical instantiation on any `D: RadialStrictVoronoiCover 30 radius`
via M2's pure-kernel `sampleCijSpecU30_certified` certificate. -/
theorem n30_sampleCij_physical_bound (D : RadialStrictVoronoiCover 30 radius) (k : Fin D.B) :
    boundaryEdgeWeight sampleCijSpecU30 D k (D.boundary.next k) ≤
      (-(5 * S / 4) : Int) / (S : ℝ) :=
  n30_ordinary_boundary_le_of_checkTree D
    (by unfold AtScaleU30 sampleCijSpecU30; rw [Q0_eq_u30_frac]; norm_num)
    (by unfold sampleCijSpecU30; norm_num)
    sampleCijSpecU30_certified k

/-- End-to-end non-vacuous physical face-area instantiation on any
`D: RadialStrictVoronoiCover 30 radius` via M2's pure-kernel `pureAreaFaceSpec_certified`. -/
theorem n30_pureAreaFace_physical_bound (D : RadialStrictVoronoiCover 30 radius) (f : D.Face) :
    scaledFaceArea D f / upperRadius ^ 2 ≤ ((14 * S / 10 : Int) : ℝ) / (S : ℝ) := by
  have hcert := physicalFaceWeight_le_of_autoCheck D (rho_lt_upperRadius D)
    (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) pureAreaFaceSpec_certified f
  have heq : scaledFaceArea D f / upperRadius ^ 2 = physicalFaceWeight pureAreaFaceSpec D f := by
    have h1 := scaledFaceArea_eq_two_rho_sq_sin_prod D (rho_lt_upperRadius D) f
    have ht := positiveTriangle_valid D.normalizedCover f
    have hva : (positiveTriangle f).a ∈ f.val := by
      rw [← positiveTriangle_vertices f]
      simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have hvb : (positiveTriangle f).b ∈ f.val := by
      rw [← positiveTriangle_vertices f]
      simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have hvc : (positiveTriangle f).c ∈ f.val := by
      rw [← positiveTriangle_vertices f]
      simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have h2 := (physicalTriangleWeight_eq_faceObj D (rho_lt_upperRadius D) pureAreaFaceSpec f
      ht.1.1 ht.2.1.1 ht.2.2.1.symm hva hvb hvc).2
    unfold physicalFaceWeight
    rw [h2]
    unfold faceObj faceLinC faceQuadA faceQuadB pureAreaFaceSpec
    dsimp only at h1 ⊢
    rw [h1]
    norm_num
    ring
  rw [heq]
  exact hcert

end
end DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
