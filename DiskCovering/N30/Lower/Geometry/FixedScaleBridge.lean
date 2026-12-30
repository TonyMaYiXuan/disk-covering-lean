module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Geometry.GraphTopology
public import DiskCovering.Energy.SupportCapacity.UnitCircleFootprint
public import DiskCovering.Geometry.Radial.BoundaryCenterWinding
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import DiskCovering.Geometry.UnitDiskVoronoi.DirectedBoundary
public import DiskCovering.Geometry.Basic.TriangleChordAngles

@[expose] public section

/-!
Fixed-scale radial transport (`λ`-scaling Lemmas B1–B6) from a prepared radial
strict Voronoi cover `D` at working radius `0 < ρ < upperRadius` to scaled
centers `c'_i = λ • c_i` at the fixed scale `Q0 = 1 / upperRadius`.

- `scaleFactor ρ:= √((1 - upperRadius²) / (1 - ρ²)) ∈ (0, 1)`.
- **B1**: Strict radial enclosure `M0 < s'_i < S0` and inner face circumradius
  `ρ'_f = λ R_f / upperRadius < 1`.
- **B2**: Exact footprint identity `cos β'_i = λ cos β_i` and algebraic
  contraction `|β'_i - β'_j| ≤ |β_i - β_j|`, `β_i + β_j < β'_i + β'_j`.
- **B3**: Irredundancy angular bounds `|β'_i - β'_j| ≤ δ'_ij ≤ β'_i + β'_j`
  without post-scaling switch-point equidistance.
- **B4**: Strict CCW owner polar order `0 < cross c'_i c'_{i+1}`, `0 < δ'_k`,
  and `∑ δ'_k = 2π`.
- **B5**: Star-polygon area identity, directed-boundary telescoping, and
  interior angle decomposition.
- **B6**: Zero-fan (`g_v = 0`) opposite-edge and vertex-potential cancellation.
-/

namespace DiskCovering.N30.Lower.Geometry.FixedScaleBridge
open DiskCovering.N30.Root (upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface (Q0 M0 S0 upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one)
open DiskCovering.N30.Lower.Classification (diagram_faces)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (Rotation cross dot length length_nonneg length_sq sqDist_eq sqNorm sqNorm_nonneg vadd vsmul vsub)
open DiskCovering.Geometry.Basic.VectorAngle
open DiskCovering.Geometry.Basic.SignedAngle
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.Radial.BoundaryCenterWinding
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount (boundary_center_far)
open DiskCovering.Energy.SupportCapacity.UnitCircleFootprint
open scoped BigOperators Classical

noncomputable section

/-- The radial scaling factor mapping the strict radial wall `√(1 - ρ²)` onto
`√(1 - upperRadius²)`. -/
def scaleFactor (ρ : ℝ) : ℝ :=
  Real.sqrt ((1 - upperRadius ^ 2) / (1 - ρ ^ 2))

theorem scaleFactor_sq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hU : ρ < upperRadius) :
    scaleFactor ρ ^ 2 = (1 - upperRadius ^ 2) / (1 - ρ ^ 2) := by
  have hu1 : upperRadius < 1 := upperRadius_lt_one
  have hnum : 0 ≤ 1 - upperRadius ^ 2 := by nlinarith [upperRadius_pos]
  have hden : 0 < 1 - ρ ^ 2 := by nlinarith
  exact Real.sq_sqrt (div_nonneg hnum hden.le)

theorem scaleFactor_pos_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hU : ρ < upperRadius) :
    0 < scaleFactor ρ ∧ scaleFactor ρ < 1 := by
  have hu0 : 0 < upperRadius := upperRadius_pos
  have hu1 : upperRadius < 1 := upperRadius_lt_one
  have hnum : 0 < 1 - upperRadius ^ 2 := by nlinarith
  have hden : 0 < 1 - ρ ^ 2 := by nlinarith
  have hlt : (1 - upperRadius ^ 2) / (1 - ρ ^ 2) < 1 := by
    rw [div_lt_one hden]
    nlinarith
  refine ⟨Real.sqrt_pos.mpr (div_pos hnum hden), ?_⟩
  rw [scaleFactor, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
  simpa only [one_pow] using hlt

/-- Scaled centers `c'_i = λ • c_i`. -/
def scaledCenter {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (i : Fin D.m) : Point :=
  scaleFactor D.rho • D.center i

/-- Scaled face witnesses `w'_f = λ • w_f`. -/
def scaledWitness {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (f : D.Face) : Point :=
  scaleFactor D.rho • D.witness f

/-- Normalized radial length `s'_i = |c'_i| / upperRadius`. -/
def scaledNormRadius {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (i : Fin D.m) : ℝ :=
  length (scaledCenter D i) / upperRadius

/-- Circle-footprint half-angle `β_i` at working radius `D.rho`. -/
def footprintHalfAngle {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (i : Fin D.m) : ℝ :=
  halfAngle D.rho (D.center i)

/-- Circle-footprint half-angle `β'_i` of the scaled center at `upperRadius`. -/
def scaledFootprintHalfAngle {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (i : Fin D.m) : ℝ :=
  halfAngle upperRadius (scaledCenter D i)

/-- Signed polar gap `δ_k` between consecutive boundary owners on `D`. -/
def polarGap {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) : ℝ :=
  Geometry.Basic.SignedAngle.value (D.center (D.boundary.owner k))
    (D.center (D.boundary.owner (D.boundary.next k)))

/-- Signed polar gap `δ'_k` between consecutive scaled boundary owners on `D'`. -/
def scaledPolarGap {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) : ℝ :=
  Geometry.Basic.SignedAngle.value (scaledCenter D (D.boundary.owner k))
    (scaledCenter D (D.boundary.owner (D.boundary.next k)))

/-! ### Elementary Positive-Scaling Invariance -/

theorem smul_eq_vsmul (a : ℝ) (p : Point) : a • p = vsmul a p := rfl

theorem sqNorm_smul (a : ℝ) (p : Point) : sqNorm (a • p) = a ^ 2 * sqNorm p := by
  dsimp [sqNorm, Prod.smul_mk]
  ring

theorem length_smul_of_pos {a : ℝ} (ha : 0 < a) (p : Point) :
    length (a • p) = a * length p := by
  unfold length
  rw [sqNorm_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

theorem sqDist_smul (a : ℝ) (p q : Point) :
    sqDist (a • p) (a • q) = a ^ 2 * sqDist p q := by
  dsimp [sqDist, Prod.smul_mk]
  ring

theorem dot_smul (a : ℝ) (p q : Point) :
    dot (a • p) (a • q) = a ^ 2 * dot p q := by
  dsimp [dot, Prod.smul_mk]
  ring

theorem cross_smul (a : ℝ) (p q : Point) :
    cross (a • p) (a • q) = a ^ 2 * cross p q := by
  dsimp [cross, Prod.smul_mk]
  ring

theorem angle_smul_of_pos {a : ℝ} (ha : 0 < a) (p q : Point) :
    angle (a • p) (a • q) = angle p q := by
  unfold angle
  rw [dot_smul, length_smul_of_pos ha, length_smul_of_pos ha]
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  congr 1
  field_simp [ha.ne']

theorem signedValue_smul_of_pos {a : ℝ} (ha : 0 < a) (p q : Point) :
    Geometry.Basic.SignedAngle.value (a • p) (a • q) = Geometry.Basic.SignedAngle.value p q := by
  unfold Geometry.Basic.SignedAngle.value
  rw [cross_smul, angle_smul_of_pos ha]
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hiff : 0 ≤ a ^ 2 * cross p q ↔ 0 ≤ cross p q :=
    mul_nonneg_iff_right_nonneg_of_pos ha2
  by_cases hc : 0 ≤ cross p q
  · simp [hc, hiff.mpr hc]
  · simp [hc, show ¬ 0 ≤ a ^ 2 * cross p q from fun h => hc (hiff.mp h)]

/-! ### Lemma B1: Strict Radial Enclosure and Inner Face Scaling -/

theorem owner_length_bounds {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    1 - D.rho ≤ length (D.center (D.boundary.owner k)) ∧
    length (D.center (D.boundary.owner k)) < Real.sqrt (1 - D.rho ^ 2) := by
  have hmem : D.boundary.owner k ∈ unitBoundaryCells D.center := D.boundary.owner_boundary k
  have hlo : 1 - D.rho ≤ length (D.center (D.boundary.owner k)) :=
    boundary_center_far D.covering hmem
  have hwall : sqNorm (D.center (D.boundary.owner k)) < 1 - D.rho ^ 2 :=
    D.radial_wall _
  have hhi : length (D.center (D.boundary.owner k)) < Real.sqrt (1 - D.rho ^ 2) := by
    unfold length
    exact Real.sqrt_lt_sqrt (sqNorm_nonneg _) hwall
  exact ⟨hlo, hhi⟩

theorem owner_abs_sub_one_le {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    |length (D.center (D.boundary.owner k)) - 1| ≤ D.rho := by
  obtain ⟨hlo, hhi⟩ := owner_length_bounds D k
  have hlt1 : Real.sqrt (1 - D.rho ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg D.rho]
  exact abs_le.mpr ⟨by linarith, by linarith [D.radius_nonneg]⟩

theorem owner_length_pos {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    0 < length (D.center (D.boundary.owner k)) := by
  have hlo := (owner_length_bounds D k).1
  linarith [D.rho_half]

/-- **Lemma B1 (upper wall)**: every scaled center satisfies `|c'_i|² < 1 - upperRadius²`. -/
theorem lemma_B1_sqNorm_lt {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (i : Fin D.m) :
    sqNorm (scaledCenter D i) < 1 - upperRadius ^ 2 := by
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hU
  have hsq := scaleFactor_sq D.radius_nonneg hU
  have hden : 0 < 1 - D.rho ^ 2 := by nlinarith [D.radius_nonneg, D.rho_half]
  rw [scaledCenter, sqNorm_smul, hsq]
  have hwall := D.radial_wall i
  have hpos : 0 < (1 - upperRadius ^ 2) / (1 - D.rho ^ 2) := by
    rw [← hsq]; exact sq_pos_of_pos hlam.1
  calc
    (1 - upperRadius ^ 2) / (1 - D.rho ^ 2) * sqNorm (D.center i)
        < (1 - upperRadius ^ 2) / (1 - D.rho ^ 2) * (1 - D.rho ^ 2) :=
          mul_lt_mul_of_pos_left hwall hpos
    _ = 1 - upperRadius ^ 2 := div_mul_cancel₀ _ hden.ne'

/-- **Lemma B1 (radial band)**: every scaled boundary owner satisfies
`1 - upperRadius < |c'_i| < √(1 - upperRadius²)`, equivalently `M0 < s'_i < S0`. -/
theorem lemma_B1_owner_length {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    1 - upperRadius < length (scaledCenter D (D.boundary.owner k)) ∧
    length (scaledCenter D (D.boundary.owner k)) < Real.sqrt (1 - upperRadius ^ 2) := by
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hU
  have hsq := scaleFactor_sq D.radius_nonneg hU
  have hu1 : upperRadius < 1 := upperRadius_lt_one
  have hlo0 : 1 - D.rho ≤ length (D.center (D.boundary.owner k)) :=
    (owner_length_bounds D k).1
  have hmul : 1 - upperRadius < scaleFactor D.rho * (1 - D.rho) := by
    have h1 : 0 < 1 - upperRadius := by linarith
    have h2 : 0 < scaleFactor D.rho * (1 - D.rho) :=
      mul_pos hlam.1 (by linarith [D.rho_half])
    have hden : 0 < 1 - D.rho ^ 2 := by nlinarith [D.radius_nonneg, D.rho_half]
    have hsq_lt : (1 - upperRadius) ^ 2 < (scaleFactor D.rho * (1 - D.rho)) ^ 2 := by
      rw [mul_pow, hsq, div_mul_eq_mul_div, lt_div_iff₀ hden]
      have hfact : (1 - upperRadius ^ 2) * (1 - D.rho) ^ 2 -
          (1 - upperRadius) ^ 2 * (1 - D.rho ^ 2) =
          2 * (1 - upperRadius) * (1 - D.rho) * (upperRadius - D.rho) := by ring
      have hpos : 0 < 2 * (1 - upperRadius) * (1 - D.rho) * (upperRadius - D.rho) := by
        have : 0 < 1 - D.rho := by linarith [D.rho_half]
        have : 0 < upperRadius - D.rho := sub_pos.mpr hU
        positivity
      linarith
    nlinarith
  constructor
  · rw [scaledCenter, length_smul_of_pos hlam.1]
    exact hmul.trans_le (mul_le_mul_of_nonneg_left hlo0 hlam.1.le)
  · unfold length
    exact Real.sqrt_lt_sqrt (sqNorm_nonneg _) (lemma_B1_sqNorm_lt D hU _)

/-- **Lemma B1 (normalized radial band)**: `M0 < s'_i < S0` for every owner. -/
theorem lemma_B1_radial_band {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    M0 < scaledNormRadius D (D.boundary.owner k) ∧
    scaledNormRadius D (D.boundary.owner k) < S0 := by
  obtain ⟨hlo, hhi⟩ := lemma_B1_owner_length D hU k
  have hu0 : 0 < upperRadius := upperRadius_pos
  unfold scaledNormRadius M0 S0 Q0
  constructor
  · rw [show 1 / upperRadius - 1 = (1 - upperRadius) / upperRadius by field_simp [hu0.ne']]
    exact div_lt_div_of_pos_right hlo hu0
  · have hS0 : Real.sqrt ((1 / upperRadius) ^ 2 - 1) =
        Real.sqrt (1 - upperRadius ^ 2) / upperRadius := by
      have hid : (1 / upperRadius) ^ 2 - 1 = (1 - upperRadius ^ 2) / upperRadius ^ 2 := by
        field_simp [hu0.ne']
      rw [hid, Real.sqrt_div (by nlinarith [upperRadius_lt_one, hu0]), Real.sqrt_sq hu0.le]
    rw [hS0]
    exact div_lt_div_of_pos_right hhi hu0

theorem scaled_owner_abs_sub_one_le {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    |length (scaledCenter D (D.boundary.owner k)) - 1| ≤ upperRadius := by
  obtain ⟨hlo, hhi⟩ := lemma_B1_owner_length D hU k
  have hle1 : Real.sqrt (1 - upperRadius ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg upperRadius]
  exact abs_le.mpr ⟨by linarith, by linarith [upperRadius_pos]⟩

theorem scaled_owner_length_pos {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    0 < length (scaledCenter D (D.boundary.owner k)) := by
  have hlo := (lemma_B1_owner_length D hU k).1
  linarith [upperRadius_lt_one]

/-- **Lemma B1 (inner faces)**: scaled witnesses remain equidistant with
normalized circumradius `ρ'_f < 1`. -/
theorem lemma_B1_face_circumradius {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (f : D.Face) {i : Fin D.m} (hi : i ∈ f.val) :
    length (vsub (scaledWitness D f) (scaledCenter D i)) / upperRadius < 1 := by
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hU
  have hu0 : 0 < upperRadius := upperRadius_pos
  have hsub : vsub (scaledWitness D f) (scaledCenter D i) =
      scaleFactor D.rho • vsub (D.witness f) (D.center i) := by
    ext <;> dsimp [scaledWitness, scaledCenter, vsub, Prod.smul_mk] <;> ring
  rw [hsub, length_smul_of_pos hlam.1, div_lt_one hu0]
  have hrod := D.witness_rod_length f hi
  have h1 : scaleFactor D.rho * length (vsub (D.witness f) (D.center i)) ≤
      scaleFactor D.rho * D.rho :=
    mul_le_mul_of_nonneg_left hrod hlam.1.le
  have h2 : scaleFactor D.rho * D.rho < upperRadius := by
    nlinarith [D.radius_nonneg]
  exact h1.trans_lt h2

/-! ### Lemma B2: Exact Footprint Identity and Algebraic Contraction -/

/-- Exact cosine scaling identity `cosine upperRadius (λ • p) = λ * cosine ρ p`. -/
theorem cosine_scaled {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hU : ρ < upperRadius)
    {p : Point} (hp : 0 < length p) :
    cosine upperRadius (scaleFactor ρ • p) = scaleFactor ρ * cosine ρ p := by
  have hlam := scaleFactor_pos_lt_one hρ0 hU
  have hsq := scaleFactor_sq hρ0 hU
  have hden : 0 < 1 - ρ ^ 2 := by nlinarith [upperRadius_lt_one]
  have h1u : 1 - upperRadius ^ 2 = scaleFactor ρ ^ 2 * (1 - ρ ^ 2) := by
    rw [hsq]
    exact (div_mul_cancel₀ _ hden.ne').symm
  unfold cosine
  rw [length_smul_of_pos hlam.1,
      show (scaleFactor ρ * length p) ^ 2 + 1 - upperRadius ^ 2 =
        (scaleFactor ρ * length p) ^ 2 + (1 - upperRadius ^ 2) by ring,
      h1u]
  field_simp [hlam.1.ne', hp.ne']
  ring

/-- **Lemma B2 (exact identity)**: `cos β'_i = λ * cos β_i` for every boundary owner. -/
theorem lemma_B2_cos_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    Real.cos (scaledFootprintHalfAngle D (D.boundary.owner k)) =
      scaleFactor D.rho * Real.cos (footprintHalfAngle D (D.boundary.owner k)) := by
  have hc0 := cosine_bounds D.radius_nonneg (by linarith [D.rho_half])
    (owner_length_pos D k) (owner_abs_sub_one_le D k)
  have hc1 := cosine_bounds upperRadius_pos.le upperRadius_lt_one
    (scaled_owner_length_pos D hU k) (scaled_owner_abs_sub_one_le D hU k)
  unfold scaledFootprintHalfAngle footprintHalfAngle halfAngle
  rw [Real.cos_arccos (by linarith [hc1.1]) hc1.2,
      Real.cos_arccos (by linarith [hc0.1]) hc0.2]
  exact cosine_scaled D.radius_nonneg hU (owner_length_pos D k)

/-- Pure algebraic contraction of `g(t) = arccos(λ cos t)` on `[0, π/2)`:
`g(a) < g(b)` and `g(b) - g(a) ≤ b - a` without derivatives or MVT. -/
theorem arccos_mul_cos_contraction {lam a b : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b < Real.pi / 2) :
    0 ≤ Real.arccos (lam * Real.cos b) - Real.arccos (lam * Real.cos a) ∧
    Real.arccos (lam * Real.cos b) - Real.arccos (lam * Real.cos a) ≤ b - a := by
  have ha_pi : a ≤ Real.pi := by linarith [Real.pi_pos]
  have hb_pi : b ≤ Real.pi := by linarith [Real.pi_pos]
  have hca_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcb_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb⟩
  have hsa_nn : 0 ≤ Real.sin a := Real.sin_nonneg_of_mem_Icc ⟨ha0, ha_pi⟩
  have hsb_nn : 0 ≤ Real.sin b := Real.sin_nonneg_of_mem_Icc ⟨ha0.trans hab, hb_pi⟩
  have hcos_le : Real.cos b ≤ Real.cos a := Real.antitoneOn_cos ⟨ha0, ha_pi⟩ ⟨ha0.trans hab, hb_pi⟩ hab
  have hlca_le : lam * Real.cos a ≤ 1 := by nlinarith [Real.cos_le_one a]
  have hlcb_le : lam * Real.cos b ≤ 1 := by nlinarith [Real.cos_le_one b]
  have hlca_pos : 0 < lam * Real.cos a := mul_pos hlam0 hca_pos
  have hlcb_pos : 0 < lam * Real.cos b := mul_pos hlam0 hcb_pos
  let α := Real.arccos (lam * Real.cos a)
  let β := Real.arccos (lam * Real.cos b)
  have hα_le_β : α ≤ β := Real.arccos_le_arccos (mul_le_mul_of_nonneg_left hcos_le hlam0.le)
  have hβ_lt_half : β < Real.pi / 2 := by
    by_contra hnot
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi _) (le_of_not_gt hnot)
    rw [Real.cos_pi_div_two, Real.cos_arccos (by linarith) hlcb_le] at hh
    linarith
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hcosα : Real.cos α = lam * Real.cos a := Real.cos_arccos (by linarith) hlca_le
  have hcosβ : Real.cos β = lam * Real.cos b := Real.cos_arccos (by linarith) hlcb_le
  have hsinα : Real.sin α = Real.sqrt (1 - (lam * Real.cos a) ^ 2) := Real.sin_arccos _
  have hsinβ : Real.sin β = Real.sqrt (1 - (lam * Real.cos b) ^ 2) := Real.sin_arccos _
  have hradA : 0 ≤ 1 - (lam * Real.cos a) ^ 2 := by nlinarith
  have hradB : 0 ≤ 1 - (lam * Real.cos b) ^ 2 := by nlinarith
  have hid : (1 - (lam * Real.cos b) ^ 2) * (1 - (lam * Real.cos a) ^ 2) -
      ((1 - lam ^ 2) * Real.cos b * Real.cos a + Real.sin b * Real.sin a) ^ 2 =
      (1 - lam ^ 2) * (Real.cos a * Real.sin b - Real.cos b * Real.sin a) ^ 2 := by
    have hsa2 : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by linarith [Real.sin_sq_add_cos_sq a]
    have hsb2 : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by linarith [Real.sin_sq_add_cos_sq b]
    linear_combination
      -(1 - lam ^ 2) * Real.cos a ^ 2 * hsb2 -
      (1 - lam ^ 2) * Real.cos b ^ 2 * hsa2 -
      Real.sin a ^ 2 * hsb2 -
      (1 - Real.cos b ^ 2) * hsa2
  have hsq_le : ((1 - lam ^ 2) * Real.cos b * Real.cos a + Real.sin b * Real.sin a) ^ 2 ≤
      (Real.sin β * Real.sin α) ^ 2 := by
    rw [mul_pow, hsinβ, hsinα, Real.sq_sqrt hradB, Real.sq_sqrt hradA]
    have h1 : 0 ≤ 1 - lam ^ 2 := by nlinarith
    have h2 : 0 ≤ (Real.cos a * Real.sin b - Real.cos b * Real.sin a) ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg h1 h2]
  have hrhs_nn : 0 ≤ Real.sin β * Real.sin α := by
    rw [hsinβ, hsinα]; positivity
  have hlhs_nn : 0 ≤ (1 - lam ^ 2) * Real.cos b * Real.cos a + Real.sin b * Real.sin a := by
    have h1 : 0 ≤ 1 - lam ^ 2 := by nlinarith
    positivity
  have hsin_prod : (1 - lam ^ 2) * Real.cos b * Real.cos a + Real.sin b * Real.sin a ≤
      Real.sin β * Real.sin α := by nlinarith
  have hcos_sub : Real.cos (b - a) ≤ Real.cos (β - α) := by
    rw [Real.cos_sub, Real.cos_sub, hcosβ, hcosα]
    linarith
  have hdiff_le : β - α ≤ b - a := by
    have h1 := Real.arccos_le_arccos hcos_sub
    rw [Real.arccos_cos (sub_nonneg.mpr hα_le_β) (by linarith),
        Real.arccos_cos (sub_nonneg.mpr hab) (by linarith)] at h1
    exact h1
  exact ⟨sub_nonneg.mpr hα_le_β, hdiff_le⟩

/-- **Lemma B2 (strict expansion and difference contraction)**:
`β_i < β'_i`, `|β'_i - β'_j| ≤ |β_i - β_j|`, and `β_i + β_j < β'_i + β'_j`. -/
theorem lemma_B2_bounds {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (i j : Fin D.B) :
    footprintHalfAngle D (D.boundary.owner i) <
      scaledFootprintHalfAngle D (D.boundary.owner i) ∧
    |scaledFootprintHalfAngle D (D.boundary.owner i) -
      scaledFootprintHalfAngle D (D.boundary.owner j)| ≤
      |footprintHalfAngle D (D.boundary.owner i) -
        footprintHalfAngle D (D.boundary.owner j)| ∧
    footprintHalfAngle D (D.boundary.owner i) +
      footprintHalfAngle D (D.boundary.owner j) <
      scaledFootprintHalfAngle D (D.boundary.owner i) +
        scaledFootprintHalfAngle D (D.boundary.owner j) := by
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hU
  have hi_mem := angle_mem D.radius_nonneg (by linarith [D.rho_half])
    (owner_length_pos D i) (owner_abs_sub_one_le D i)
  have hj_mem := angle_mem D.radius_nonneg (by linarith [D.rho_half])
    (owner_length_pos D j) (owner_abs_sub_one_le D j)
  have hi'_mem := angle_mem upperRadius_pos.le upperRadius_lt_one
    (scaled_owner_length_pos D hU i) (scaled_owner_abs_sub_one_le D hU i)
  have hj'_mem := angle_mem upperRadius_pos.le upperRadius_lt_one
    (scaled_owner_length_pos D hU j) (scaled_owner_abs_sub_one_le D hU j)
  have heq (k : Fin D.B) :
      scaledFootprintHalfAngle D (D.boundary.owner k) =
        Real.arccos (scaleFactor D.rho * Real.cos (footprintHalfAngle D (D.boundary.owner k))) := by
    have hk'_mem := angle_mem upperRadius_pos.le upperRadius_lt_one
      (scaled_owner_length_pos D hU k) (scaled_owner_abs_sub_one_le D hU k)
    rw [← lemma_B2_cos_eq D hU k]
    exact (Real.arccos_cos hk'_mem.1 (by linarith [hk'_mem.2, Real.pi_pos])).symm
  have hstrict (k : Fin D.B) :
      footprintHalfAngle D (D.boundary.owner k) <
        scaledFootprintHalfAngle D (D.boundary.owner k) := by
    have hk_mem : footprintHalfAngle D (D.boundary.owner k) ∈ Set.Ico (0 : ℝ) (Real.pi / 2) :=
      angle_mem D.radius_nonneg (by linarith [D.rho_half])
        (owner_length_pos D k) (owner_abs_sub_one_le D k)
    have hcos_pos : 0 < Real.cos (footprintHalfAngle D (D.boundary.owner k)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hk_mem.1, Real.pi_pos], hk_mem.2⟩
    have hlt : scaleFactor D.rho * Real.cos (footprintHalfAngle D (D.boundary.owner k)) <
        Real.cos (footprintHalfAngle D (D.boundary.owner k)) := by
      nlinarith [hlam.2, hcos_pos]
    rw [heq k]
    have hleft : footprintHalfAngle D (D.boundary.owner k) =
        Real.arccos (Real.cos (footprintHalfAngle D (D.boundary.owner k))) :=
      (Real.arccos_cos hk_mem.1 (by linarith [hk_mem.2, Real.pi_pos])).symm
    conv_lhs => rw [hleft]
    have hprod_pos : 0 < scaleFactor D.rho * Real.cos (footprintHalfAngle D (D.boundary.owner k)) :=
      mul_pos hlam.1 hcos_pos
    exact Real.arccos_lt_arccos (by linarith) hlt (Real.cos_le_one _)
  refine ⟨hstrict i, ?_, add_lt_add (hstrict i) (hstrict j)⟩
  rw [heq i, heq j]
  let βi := footprintHalfAngle D (D.boundary.owner i)
  let βj := footprintHalfAngle D (D.boundary.owner j)
  change |Real.arccos (scaleFactor D.rho * Real.cos βi) -
      Real.arccos (scaleFactor D.rho * Real.cos βj)| ≤ |βi - βj|
  change βi ∈ Set.Ico (0 : ℝ) (Real.pi / 2) at hi_mem
  change βj ∈ Set.Ico (0 : ℝ) (Real.pi / 2) at hj_mem
  by_cases hij : βi ≤ βj
  · have hc := arccos_mul_cos_contraction hlam.1 hlam.2 hi_mem.1 hij hj_mem.2
    rw [abs_sub_comm (Real.arccos _), abs_of_nonneg hc.1,
        abs_sub_comm βi βj, abs_of_nonneg (sub_nonneg.mpr hij)]
    exact hc.2
  · have hji : βj ≤ βi := le_of_not_ge hij
    have hc := arccos_mul_cos_contraction hlam.1 hlam.2 hj_mem.1 hji hi_mem.2
    rw [abs_of_nonneg hc.1, abs_of_nonneg (sub_nonneg.mpr hji)]
    exact hc.2

/-! ### Lemma B4: Strict CCW Polar Order (`D ⇒ D'`) -/

private theorem axis_cross_positive {a b : Point} {r : ℝ}
    (ha : sqNorm a < 1 - r ^ 2) (hb : sqNorm b < 1 - r ^ 2)
    (he : sqDist (1, 0) a = sqDist (1, 0) b) (hd : sqDist (1, 0) a ≤ r ^ 2)
    (ht : a.2 < b.2) : 0 < cross a b := by
  let x := 1 - a.1
  let y := a.2
  let z := 1 - b.1
  let t := b.2
  let d := x ^ 2 + y ^ 2
  have heq : d = z ^ 2 + t ^ 2 := by
    simpa [d, x, y, z, t, sqDist, sub_zero, zero_sub] using he
  have hsmall : d ≤ r ^ 2 := by simpa [d, x, y, sqDist] using hd
  have d0 : 0 ≤ d := by dsimp [d]; positivity
  have hx : d < x := by dsimp [d, x, y, sqNorm] at *; nlinarith only [ha, hsmall]
  have hz : d < z := by dsimp [z, t, sqNorm] at hb heq ⊢; nlinarith only [hb, heq, hsmall]
  have hgram : x * z + y * t ≤ d := by
    have h₁ : x ^ 2 + y ^ 2 = d := rfl
    nlinarith only [sq_nonneg (x - z), sq_nonneg (y - t), h₁, heq]
  have prod := mul_pos (sub_pos.mpr ht)
    (show 0 < x + z - d - (x * z + y * t) by linarith)
  have identity : (x + z) * ((1 - x) * t - (1 - z) * y) =
      (t - y) * (x + z - d - (x * z + y * t)) := by
    have he₁ : x ^ 2 + y ^ 2 = d := rfl
    linear_combination -t * he₁ - y * heq
  have H : 0 < (1 - x) * t - (1 - z) * y :=
    (mul_pos_iff_of_pos_left (show 0 < x + z by linarith)).mp (identity.symm ▸ prod)
  simpa [x, z, y, t, cross, mul_comm] using H

/-- Consecutive boundary-owner centers have strictly positive cross product. -/
theorem owner_gap_positive {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    0 < cross (D.center (D.boundary.owner k))
      (D.center (D.boundary.owner (D.boundary.next k))) := by
  let q := D.boundary.switch k
  let a := D.center (D.boundary.owner k)
  let b := D.center (D.boundary.owner (D.boundary.next k))
  have hu : sqNorm q = 1 := D.boundary.switch_unit k
  have hn : 0 < sqNorm q := by rw [hu]; norm_num
  let rot := Rotation.align q hn
  have hq : rot.apply q = (1, 0) := by
    simpa [rot, hu] using Rotation.align_axis q hn
  have hdir := switch_cross_negative D.boundary D.normalizedCover D.rho_half k
  change cross (vsub b a) q < 0 at hdir
  rw [← rotation_cross rot] at hdir
  have hsub : rot.apply (vsub b a) = vsub (rot.apply b) (rot.apply a) := by
    ext <;> dsimp [Rotation.apply, vsub] <;> ring
  rw [hsub, hq] at hdir
  have ht : (rot.apply a).2 < (rot.apply b).2 := by
    dsimp [cross, vsub] at hdir; linarith only [hdir]
  have hEq : sqDist q a = sqDist q b := D.boundary.switch_equidistant k
  have hrod : sqDist q a ≤ D.rho ^ 2 := (D.anchor_rods k).2
  rw [← rot.sqDist_apply q a, ← rot.sqDist_apply q b, hq] at hEq
  rw [← rot.sqDist_apply q a, hq] at hrod
  rw [← rotation_cross rot]
  exact axis_cross_positive (by rw [rot.sqNorm_apply]; exact D.radial_wall _)
    (by rw [rot.sqNorm_apply]; exact D.radial_wall _) hEq hrod ht

theorem polarGap_eq_angle {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    polarGap D k = angle (D.center (D.boundary.owner k))
      (D.center (D.boundary.owner (D.boundary.next k))) := by
  unfold polarGap Geometry.Basic.SignedAngle.value
  simp [(owner_gap_positive D k).le]

theorem polarGap_pos {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    0 < polarGap D k := by
  rw [polarGap_eq_angle]
  exact (angle_pos_lt_pi_of_cross_pos (owner_gap_positive D k)).1

theorem polarGap_sum {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (∑ k : Fin D.B, polarGap D k) = 2 * Real.pi := by
  have hturn := boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ k : Fin D.B, polarGap D k / (2 * Real.pi)) = 1 at hturn
  rw [← Finset.sum_div] at hturn
  simpa only [one_mul] using (div_eq_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp hturn

/-- **Lemma B4 (strict CCW polar order on `D'`)**: scaling preserves polar gaps,
strict CCW orientation, and total turn `2π`. -/
theorem lemma_B4_ccw_order {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    (∀ k : Fin D.B, scaledPolarGap D k = polarGap D k) ∧
    (∀ k : Fin D.B, 0 < cross (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (D.boundary.next k)))) ∧
    (∀ k : Fin D.B, 0 < scaledPolarGap D k) ∧
    (∑ k : Fin D.B, scaledPolarGap D k) = 2 * Real.pi := by
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hU
  have heq (k : Fin D.B) : scaledPolarGap D k = polarGap D k :=
    signedValue_smul_of_pos hlam.1 _ _
  refine ⟨heq, ?_, ?_, ?_⟩
  · intro k
    rw [scaledCenter, scaledCenter, cross_smul]
    exact mul_pos (sq_pos_of_pos hlam.1) (owner_gap_positive D k)
  · intro k
    rw [heq k]
    exact polarGap_pos D k
  · simp_rw [heq]
    exact polarGap_sum D

/-! ### Lemma B3: Irredundancy Angular Bounds (`D ⇒ D'`) -/

/-- Triangle inequality for planar vector angles `angle u w ≤ angle u v + angle v w`. -/
theorem angle_triangle {u v w : Point} (hu : 0 < length u) (hv : 0 < length v)
    (hw : 0 < length w) :
    angle u w ≤ angle u v + angle v w := by
  by_cases hpi : Real.pi ≤ angle u v + angle v w
  · exact (angle_mem_Icc u w).2.trans hpi
  have hvsq : 0 < sqNorm v := by nlinarith [length_sq v]
  let rot := Rotation.align v hvsq
  let u' := rot.apply u
  let v' := rot.apply v
  let w' := rot.apply w
  have hv' : v' = (length v, 0) := Rotation.align_axis v hvsq
  have hlu : length u' = length u := by
    change Real.sqrt (sqNorm (rot.apply u)) = Real.sqrt (sqNorm u)
    rw [rot.sqNorm_apply]
  have hlw : length w' = length w := by
    change Real.sqrt (sqNorm (rot.apply w)) = Real.sqrt (sqNorm w)
    rw [rot.sqNorm_apply]
  have hvlen : length (length v, 0) = length v := by
    have hsq : sqNorm (length v, 0) = length v ^ 2 := by dsimp [sqNorm]; ring
    change Real.sqrt (sqNorm (length v, 0)) = length v
    rw [hsq, Real.sqrt_sq hv.le]
  have hu1 : u'.1 = length u * Real.cos (angle u v) := by
    have hdot := gram u' v'
    rw [hv', hlu, hvlen] at hdot
    have hdot' : dot u' (length v, 0) = u'.1 * length v := by dsimp [dot]; ring
    rw [hdot', show angle u' (length v, 0) = angle u v by
      rw [← hv']; exact rotation_angle rot u v] at hdot
    exact mul_right_cancel₀ hv.ne' (by linarith)
  have hw1 : w'.1 = length w * Real.cos (angle v w) := by
    have hdot := gram v' w'
    rw [hv', hlw, hvlen] at hdot
    have hdot' : dot (length v, 0) w' = length v * w'.1 := by dsimp [dot]; ring
    rw [hdot', show angle (length v, 0) w' = angle v w by
      rw [← hv']; exact rotation_angle rot v w] at hdot
    exact mul_left_cancel₀ hv.ne' (by linarith)
  have hu2_sq : u'.2 ^ 2 = (length u * Real.sin (angle u v)) ^ 2 := by
    have hsq : u'.1 ^ 2 + u'.2 ^ 2 = length u ^ 2 := by
      have := length_sq u'; rw [hlu] at this; exact this.symm
    rw [hu1] at hsq
    linear_combination hsq - length u ^ 2 * Real.sin_sq_add_cos_sq (angle u v)
  have hw2_sq : w'.2 ^ 2 = (length w * Real.sin (angle v w)) ^ 2 := by
    have hsq : w'.1 ^ 2 + w'.2 ^ 2 = length w ^ 2 := by
      have := length_sq w'; rw [hlw] at this; exact this.symm
    rw [hw1] at hsq
    linear_combination hsq - length w ^ 2 * Real.sin_sq_add_cos_sq (angle v w)
  have hsu : 0 ≤ Real.sin (angle u v) := Real.sin_nonneg_of_mem_Icc (angle_mem_Icc u v)
  have hsw : 0 ≤ Real.sin (angle v w) := Real.sin_nonneg_of_mem_Icc (angle_mem_Icc v w)
  have habs_u2 : |u'.2| = length u * Real.sin (angle u v) := by
    rw [← Real.sqrt_sq_eq_abs, hu2_sq, Real.sqrt_sq (mul_nonneg hu.le hsu)]
  have habs_w2 : |w'.2| = length w * Real.sin (angle v w) := by
    rw [← Real.sqrt_sq_eq_abs, hw2_sq, Real.sqrt_sq (mul_nonneg hw.le hsw)]
  have hprod_ge : -(length u * Real.sin (angle u v) * (length w * Real.sin (angle v w))) ≤
      u'.2 * w'.2 := by
    rw [← habs_u2, ← habs_w2, ← abs_mul]
    exact neg_abs_le _
  have hdot_uw : length u * length w * Real.cos (angle u v + angle v w) ≤ dot u w := by
    rw [← rotation_dot rot u w]
    change _ ≤ u'.1 * w'.1 + u'.2 * w'.2
    rw [Real.cos_add, hu1, hw1]
    linarith
  have hcos : Real.cos (angle u v + angle v w) ≤ Real.cos (angle u w) := by
    rw [gram u w] at hdot_uw
    exact (mul_le_mul_iff_right₀ (mul_pos hu hw)).mp hdot_uw
  have hsum0 : 0 ≤ angle u v + angle v w :=
    add_nonneg (angle_mem_Icc u v).1 (angle_mem_Icc v w).1
  have h1 := Real.arccos_le_arccos hcos
  rw [Real.arccos_cos (angle_mem_Icc u w).1 (angle_mem_Icc u w).2,
      Real.arccos_cos hsum0 (le_of_not_ge hpi)] at h1
  exact h1

/-- Affine ray-projection helper for Lemma B3: if `y = s • x` lies on the chord
`[e1, e2]` where `f(p) = |p - a|² - |p - b|²` is negative at `e1, e2`, while
`f(0) > 0` and `f(x) = 0`, we obtain a contradiction. -/
private theorem ray_chord_power_contradiction {a b x d : Point} {c_ang s_ang : ℝ}
    (hd_unit : sqNorm d = 1) (hx_unit : sqNorm x = 1)
    (hc_pos : 0 < c_ang) (hs_nn : 0 ≤ s_ang) (hcs : c_ang ^ 2 + s_ang ^ 2 = 1)
    (hdx : c_ang ≤ dot d x)
    (hf0 : 0 < sqNorm a - sqNorm b) (hxe : sqDist x a = sqDist x b)
    (hf_e1 : sqDist (c_ang * d.1 + s_ang * (-d.2), c_ang * d.2 + s_ang * d.1) a -
      sqDist (c_ang * d.1 + s_ang * (-d.2), c_ang * d.2 + s_ang * d.1) b < 0)
    (hf_e2 : sqDist (c_ang * d.1 - s_ang * (-d.2), c_ang * d.2 - s_ang * d.1) a -
      sqDist (c_ang * d.1 - s_ang * (-d.2), c_ang * d.2 - s_ang * d.1) b < 0) : False := by
  let dperp : Point := (-d.2, d.1)
  let e1 : Point := (c_ang * d.1 + s_ang * dperp.1, c_ang * d.2 + s_ang * dperp.2)
  let e2 : Point := (c_ang * d.1 - s_ang * dperp.1, c_ang * d.2 - s_ang * dperp.2)
  have hdx_pos : 0 < dot d x := lt_of_lt_of_le hc_pos hdx
  let s : ℝ := c_ang / dot d x
  have hs_pos : 0 < s := div_pos hc_pos hdx_pos
  have hs_le1 : s ≤ 1 := (div_le_one hdx_pos).mpr hdx
  let y : Point := s • x
  have hdy : dot d y = c_ang := by
    have hsm : dot d (s • x) = s * dot d x := by dsimp [dot, Prod.smul_mk]; ring
    change dot d (s • x) = c_ang
    rw [hsm]
    exact div_mul_cancel₀ _ hdx_pos.ne'
  have hy_sq : sqNorm y ≤ 1 := by
    rw [sqNorm_smul, hx_unit, mul_one]
    nlinarith only [hs_pos, hs_le1]
  have hy_decomp : y = (dot d y * d.1 + dot dperp y * dperp.1,
      dot d y * d.2 + dot dperp y * dperp.2) := by
    ext <;> dsimp [dot, dperp, sqNorm] at hd_unit ⊢
    · linear_combination -y.1 * hd_unit
    · linear_combination -y.2 * hd_unit
  have hy_orth : dot d y ^ 2 + dot dperp y ^ 2 = sqNorm y := by
    dsimp [dot, dperp, sqNorm] at hd_unit ⊢
    linear_combination (y.1 ^ 2 + y.2 ^ 2) * hd_unit
  have hperp_sq : dot dperp y ^ 2 ≤ s_ang ^ 2 := by
    rw [hdy] at hy_orth
    linarith only [hy_orth, hy_sq, hcs]
  have hfy_neg : sqDist y a - sqDist y b < 0 := by
    by_cases hsin0 : s_ang = 0
    · have hp0 : dot dperp y = 0 := by nlinarith only [hperp_sq, hsin0]
      have hye1 : y = e1 := by
        rw [hy_decomp, hdy, hp0]
        ext <;> simp [e1, hsin0]
      rw [hye1]; exact hf_e1
    · have hsin_pos : 0 < s_ang := lt_of_le_of_ne hs_nn (Ne.symm hsin0)
      have habs_p : -s_ang ≤ dot dperp y ∧ dot dperp y ≤ s_ang := by
        constructor <;> nlinarith only [hperp_sq, hsin_pos]
      let t : ℝ := (s_ang + dot dperp y) / (2 * s_ang)
      have ht0 : 0 ≤ t := div_nonneg (by linarith only [habs_p.1]) (by positivity)
      have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [habs_p.2])
      have hcoeff : (2 * t - 1) * s_ang = dot dperp y := by
        dsimp [t]; field_simp [hsin_pos.ne']; ring
      have hy_comb : y = (t * e1.1 + (1 - t) * e2.1, t * e1.2 + (1 - t) * e2.2) := by
        apply Prod.ext
        · have h1 := congrArg Prod.fst hy_decomp
          rw [hdy] at h1
          dsimp [e1, e2] at h1 ⊢
          linear_combination h1 - hcoeff * dperp.1
        · have h2 := congrArg Prod.snd hy_decomp
          rw [hdy] at h2
          dsimp [e1, e2] at h2 ⊢
          linear_combination h2 - hcoeff * dperp.2
      have haff : sqDist y a - sqDist y b =
          t * (sqDist e1 a - sqDist e1 b) + (1 - t) * (sqDist e2 a - sqDist e2 b) := by
        rw [hy_comb]
        dsimp [sqDist]
        ring
      rw [haff]
      by_cases ht_zero : t = 0
      · rw [ht_zero]; linarith only [hf_e2]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
        have h1 : t * (sqDist e1 a - sqDist e1 b) < 0 := mul_neg_of_pos_of_neg ht_pos hf_e1
        have h2 : (1 - t) * (sqDist e2 a - sqDist e2 b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith only [ht1]) hf_e2.le
        linarith only [h1, h2]
  have hray : sqDist y a - sqDist y b =
      s * (sqDist x a - sqDist x b) + (1 - s) * (sqNorm a - sqNorm b) := by
    dsimp [y, sqDist, sqNorm, Prod.smul_mk]
    ring
  rw [hxe, sub_self, mul_zero, zero_add] at hray
  have hge : 0 ≤ (1 - s) * (sqNorm a - sqNorm b) :=
    mul_nonneg (by linarith only [hs_le1]) hf0.le
  linarith only [hfy_neg, hray, hge]

/-- Non-inclusion via affine power difference along the ray `0 → x`:
if two centers inside the radial wall share an equidistant unit point `x`
covered at radius `ρ`, then `|β_a - β_b| ≤ angle a b`. -/
private theorem abs_halfAngle_sub_le_angle {ρ : ℝ} {a b x : Point}
    (hρ0 : 0 ≤ ρ) (hρhalf : ρ < 1 / 2)
    (ha_lo : 1 - ρ ≤ length a) (ha_wall : sqNorm a < 1 - ρ ^ 2)
    (hb_lo : 1 - ρ ≤ length b) (hb_wall : sqNorm b < 1 - ρ ^ 2)
    (hx_unit : sqNorm x = 1) (hxe : sqDist x a = sqDist x b)
    (hxb : sqDist x b ≤ ρ ^ 2) :
    halfAngle ρ a - halfAngle ρ b ≤ angle a b := by
  by_contra! hlt
  have hρ1 : ρ < 1 := by linarith
  have ha_pos : 0 < length a := by linarith
  have hb_pos : 0 < length b := by linarith
  have ha_abs : |length a - 1| ≤ ρ := by
    have h1 : length a < 1 := by
      have := length_sq a; nlinarith [length_nonneg a, sq_nonneg ρ]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb_abs : |length b - 1| ≤ ρ := by
    have h1 : length b < 1 := by
      have := length_sq b; nlinarith [length_nonneg b, sq_nonneg ρ]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ha_mem := angle_mem hρ0 hρ1 ha_pos ha_abs
  have hb_mem := angle_mem hρ0 hρ1 hb_pos hb_abs
  have hca := cosine_bounds hρ0 hρ1 ha_pos ha_abs
  have hcb := cosine_bounds hρ0 hρ1 hb_pos hb_abs
  have hβ_lt : halfAngle ρ b < halfAngle ρ a := by
    linarith [(angle_mem_Icc a b).1]
  have hcos_lt : cosine ρ a < cosine ρ b := by
    have h := Real.strictAntiOn_cos ⟨hb_mem.1, by linarith [hb_mem.2, Real.pi_pos]⟩
      ⟨ha_mem.1, by linarith [ha_mem.2, Real.pi_pos]⟩ hβ_lt
    unfold halfAngle at h
    rwa [Real.cos_arccos (by linarith [hca.1]) hca.2,
         Real.cos_arccos (by linarith [hcb.1]) hcb.2] at h
  have hprod_lt : length a * length b < 1 - ρ ^ 2 := by
    have hsq : (length a * length b) ^ 2 < (1 - ρ ^ 2) ^ 2 := by
      rw [mul_pow, length_sq a, length_sq b]
      have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
      nlinarith [sqNorm_nonneg a, sqNorm_nonneg b]
    have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
    nlinarith [mul_pos ha_pos hb_pos]
  have hlen_lt : length b < length a := by
    unfold cosine at hcos_lt
    have hmul : ((length a) ^ 2 + 1 - ρ ^ 2) * (2 * length b) <
        ((length b) ^ 2 + 1 - ρ ^ 2) * (2 * length a) := by
      rwa [div_lt_div_iff₀ (by positivity) (by positivity)] at hcos_lt
    have hfact : ((length b) ^ 2 + 1 - ρ ^ 2) * (2 * length a) -
        ((length a) ^ 2 + 1 - ρ ^ 2) * (2 * length b) =
        2 * (length a - length b) * (1 - ρ ^ 2 - length a * length b) := by ring
    have hpos : 0 < 2 * (length a - length b) * (1 - ρ ^ 2 - length a * length b) := by linarith
    have h2 : 0 < 1 - ρ ^ 2 - length a * length b := by linarith
    nlinarith
  have hf0 : 0 < sqNorm a - sqNorm b := by
    rw [← length_sq a, ← length_sq b]
    nlinarith
  let d : Point := direction b
  have hd_unit : sqNorm d = 1 := direction_unit hb_pos
  let βb := halfAngle ρ b
  have he_prop (s : ℝ) (hs : s ^ 2 = 1) :
      let e : Point := (Real.cos βb * d.1 + s * Real.sin βb * (-d.2),
        Real.cos βb * d.2 + s * Real.sin βb * d.1)
      sqDist e a < sqDist e b := by
    intro e
    have he_unit : sqNorm e = 1 := by
      have hc2 := Real.sin_sq_add_cos_sq βb
      dsimp [e, sqNorm] at hd_unit ⊢
      linear_combination (Real.cos βb ^ 2 + s ^ 2 * Real.sin βb ^ 2) * hd_unit +
        Real.sin βb ^ 2 * hs + hc2
    have he_len : length e = 1 := by simp [length, he_unit]
    have hdot_be : dot b e = length b * Real.cos βb := by
      have hb_dir := center_direction hb_pos
      have h1 : b.1 = length b * d.1 := congrArg Prod.fst hb_dir
      have h2 : b.2 = length b * d.2 := congrArg Prod.snd hb_dir
      dsimp [e, dot, sqNorm] at hd_unit ⊢
      rw [h1, h2]
      linear_combination length b * Real.cos βb * hd_unit
    have hsq_eb : sqDist e b = ρ ^ 2 := by
      rw [sqDist_eq, he_unit, ← length_sq b, show dot e b = dot b e by dsimp [dot]; ring, hdot_be]
      have hcb_eq : Real.cos βb = cosine ρ b := Real.cos_arccos (by linarith [hcb.1]) hcb.2
      rw [hcb_eq]
      unfold cosine
      field_simp [hb_pos.ne']
      ring
    have hang_be : angle b e = βb := by
      have hcos_be : Real.cos (angle b e) = Real.cos βb := by
        have hg := gram b e
        rw [he_len, mul_one, hdot_be] at hg
        exact mul_left_cancel₀ hb_pos.ne' hg.symm
      have h1 := congrArg Real.arccos hcos_be
      rw [Real.arccos_cos (angle_mem_Icc b e).1 (angle_mem_Icc b e).2,
          Real.arccos_cos hb_mem.1 (by linarith [hb_mem.2, Real.pi_pos])] at h1
      exact h1
    have hang_ae : angle a e < halfAngle ρ a := by
      have htri := angle_triangle ha_pos hb_pos (by rw [he_len]; norm_num)
      rw [hang_be] at htri
      linarith
    have hcos_ae : cosine ρ a < Real.cos (angle a e) := by
      have h := Real.strictAntiOn_cos ⟨(angle_mem_Icc a e).1, (angle_mem_Icc a e).2⟩
        ⟨ha_mem.1, by linarith [ha_mem.2, Real.pi_pos]⟩ hang_ae
      unfold halfAngle at h
      rwa [Real.cos_arccos (by linarith [hca.1]) hca.2] at h
    have hsq_ea : sqDist e a < ρ ^ 2 := by
      rw [sqDist_eq, he_unit, ← length_sq a,
          show dot e a = dot a e by dsimp [dot]; ring, gram a e, he_len, mul_one]
      unfold cosine at hcos_ae
      have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * length a)).mp hcos_ae
      linarith
    linarith
  have hf_e1 : sqDist (Real.cos βb * d.1 + Real.sin βb * (-d.2),
        Real.cos βb * d.2 + Real.sin βb * d.1) a -
      sqDist (Real.cos βb * d.1 + Real.sin βb * (-d.2),
        Real.cos βb * d.2 + Real.sin βb * d.1) b < 0 := by
    simpa [one_mul] using sub_neg.mpr (he_prop 1 (by norm_num))
  have hf_e2 : sqDist (Real.cos βb * d.1 - Real.sin βb * (-d.2),
        Real.cos βb * d.2 - Real.sin βb * d.1) a -
      sqDist (Real.cos βb * d.1 - Real.sin βb * (-d.2),
        Real.cos βb * d.2 - Real.sin βb * d.1) b < 0 := by
    have h := sub_neg.mpr (he_prop (-1) (by norm_num))
    simpa [neg_one_mul, sub_eq_add_neg] using h
  have hx_ang : angle b x ≤ βb := covered_angle hρ0 hρ1 hb_pos hb_abs hx_unit hxb
  have hcos_bx : Real.cos βb ≤ Real.cos (angle b x) :=
    Real.antitoneOn_cos ⟨(angle_mem_Icc b x).1, (angle_mem_Icc b x).2⟩
      ⟨hb_mem.1, by linarith [hb_mem.2, Real.pi_pos]⟩ hx_ang
  have hcos_βb_pos : 0 < Real.cos βb :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hb_mem.1, Real.pi_pos], hb_mem.2⟩
  have hsin_nn : 0 ≤ Real.sin βb :=
    Real.sin_nonneg_of_mem_Icc ⟨hb_mem.1, by linarith [hb_mem.2, Real.pi_pos]⟩
  have hdot_dx : dot d x = Real.cos (angle b x) := by
    have hx_len : length x = 1 := by simp [length, hx_unit]
    have hg := gram b x
    rw [hx_len, mul_one] at hg
    have hb_dir := center_direction hb_pos
    have h1 : b.1 = length b * d.1 := congrArg Prod.fst hb_dir
    have h2 : b.2 = length b * d.2 := congrArg Prod.snd hb_dir
    have hd_eq : dot b x = length b * dot d x := by
      dsimp [dot]; rw [h1, h2]; ring
    rw [hd_eq] at hg
    exact mul_left_cancel₀ hb_pos.ne' hg
  exact ray_chord_power_contradiction hd_unit hx_unit hcos_βb_pos hsin_nn
    (by linarith [Real.sin_sq_add_cos_sq βb]) (hdot_dx ▸ hcos_bx) hf0 hxe hf_e1 hf_e2

/-- **Lemma B3 (unscaled)**: `|β_i - β_j| ≤ δ_k ≤ β_i + β_j` on original `D`. -/
theorem lemma_B3_unscaled {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    let i := D.boundary.owner k
    let j := D.boundary.owner (D.boundary.next k)
    |footprintHalfAngle D i - footprintHalfAngle D j| ≤ polarGap D k ∧
    polarGap D k ≤ footprintHalfAngle D i + footprintHalfAngle D j := by
  intro i j
  let q := D.boundary.switch k
  have hq_unit : sqNorm q = 1 := D.boundary.switch_unit k
  have hqi : sqDist q (D.center i) ≤ D.rho ^ 2 := (D.anchor_rods k).2
  have hqe : sqDist q (D.center i) = sqDist q (D.center j) := D.boundary.switch_equidistant k
  have hqj : sqDist q (D.center j) ≤ D.rho ^ 2 := hqe ▸ hqi
  have hρ1 : D.rho < 1 := by linarith [D.rho_half]
  constructor
  · rw [polarGap_eq_angle D k]
    have h1 := abs_halfAngle_sub_le_angle D.radius_nonneg D.rho_half
      (owner_length_bounds D k).1 (D.radial_wall i)
      (owner_length_bounds D (D.boundary.next k)).1 (D.radial_wall j)
      hq_unit hqe hqj
    have h2 := abs_halfAngle_sub_le_angle D.radius_nonneg D.rho_half
      (owner_length_bounds D (D.boundary.next k)).1 (D.radial_wall j)
      (owner_length_bounds D k).1 (D.radial_wall i)
      hq_unit hqe.symm hqi
    rw [angle_symm] at h2
    unfold footprintHalfAngle
    exact abs_le.mpr ⟨by linarith, h1⟩
  · have hturn := center_edge_turn D.boundary D.normalizedCover D.rho_half k
    have hval : Geometry.Basic.SignedAngle.value (D.center i) (D.center j) =
        Geometry.Basic.SignedAngle.value (D.center i) q +
        Geometry.Basic.SignedAngle.value q (D.center j) := by
      unfold Geometry.Basic.SignedAngle.turn at hturn
      rw [← add_div] at hturn
      exact (div_left_inj₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp hturn
    have hci : angle (D.center i) q ≤ footprintHalfAngle D i :=
      covered_angle D.radius_nonneg hρ1 (owner_length_pos D k)
        (owner_abs_sub_one_le D k) hq_unit hqi
    have hcj : angle (D.center j) q ≤ footprintHalfAngle D j :=
      covered_angle D.radius_nonneg hρ1 (owner_length_pos D (D.boundary.next k))
        (owner_abs_sub_one_le D (D.boundary.next k)) hq_unit hqj
    have hle1 : Geometry.Basic.SignedAngle.value (D.center i) q ≤ angle (D.center i) q := by
      rw [← abs_value]; exact le_abs_self _
    have hle2 : Geometry.Basic.SignedAngle.value q (D.center j) ≤ angle (D.center j) q := by
      rw [← angle_symm, ← abs_value]; exact le_abs_self _
    change Geometry.Basic.SignedAngle.value (D.center i) (D.center j) ≤ _
    linarith

/-- **Lemma B3 (scaled `D'`)**: `|β'_i - β'_j| ≤ δ'_k ≤ β'_i + β'_j` using zero
post-scaling switch-point equidistance. -/
theorem lemma_B3_scaled {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    let i := D.boundary.owner k
    let j := D.boundary.owner (D.boundary.next k)
    |scaledFootprintHalfAngle D i - scaledFootprintHalfAngle D j| ≤ scaledPolarGap D k ∧
    scaledPolarGap D k ≤ scaledFootprintHalfAngle D i + scaledFootprintHalfAngle D j := by
  intro i j
  have hB3 := lemma_B3_unscaled D k
  have hB2 := lemma_B2_bounds D hU k (D.boundary.next k)
  have hB4 := (lemma_B4_ccw_order D hU).1 k
  rw [hB4]
  exact ⟨hB2.2.1.trans hB3.1, hB3.2.trans hB2.2.2.le⟩

/-! ### Lemmas B5 & B6: Star-Polygon Area, Angle Decomposition, and Zero-Fan Cancellation -/

/-- Oriented scaled triangle area of a face `f: D.Face`. -/
def scaledFaceArea {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (f : D.Face) : ℝ :=
  (∑ e ∈ directedEdges (positiveTriangle f),
    cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2

/-- Star-sector area `(1/2) |c'_k| |c'_{k+1}| sin δ'_k` of a boundary edge. -/
def scaledSectorArea {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) : ℝ :=
  (1 / 2 : ℝ) * length (scaledCenter D (D.boundary.owner k)) *
    length (scaledCenter D (D.boundary.owner (D.boundary.next k))) *
    Real.sin (scaledPolarGap D k)

theorem scaledSectorArea_eq_half_cross {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    scaledSectorArea D k =
      cross (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) / 2 := by
  unfold scaledSectorArea scaledPolarGap
  rw [cross_value]
  ring

theorem scaledSectorArea_pos {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    0 < scaledSectorArea D k := by
  rw [scaledSectorArea_eq_half_cross]
  exact div_pos ((lemma_B4_ccw_order D hU).2.1 k) (by norm_num)

theorem scaledSectorArea_normalized {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    scaledSectorArea D k / upperRadius ^ 2 =
      (1 / 2 : ℝ) * scaledNormRadius D (D.boundary.owner k) *
        scaledNormRadius D (D.boundary.owner (D.boundary.next k)) *
        Real.sin (scaledPolarGap D k) := by
  unfold scaledSectorArea scaledNormRadius
  ring

/-- **Lemma B5 (star-polygon area telescoping)**: the sum of all scaled face
areas equals the sum of positively oriented boundary star-sector areas. -/
theorem lemma_B5_area_telescoping {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (∑ f : D.Face, scaledFaceArea D f) = ∑ k : Fin D.B, scaledSectorArea D k := by
  let wt : Fin D.m × Fin D.m → ℝ := fun e => cross (scaledCenter D e.1) (scaledCenter D e.2)
  have hsum := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
    (Finset.univ : Finset D.Face) (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt, cross]; ring)
  rw [(diagram_faces D).1] at hsum
  have hcycle : ∑ e ∈ outerEdges D.boundary, wt e =
      ∑ k : Fin D.B, wt (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) := by
    rw [outerEdges, Finset.sum_image]
    intro i _ j _ he
    exact D.boundary.owner_injective (congrArg Prod.fst he)
  rw [hcycle] at hsum
  unfold scaledFaceArea
  rw [← Finset.sum_div, hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (scaledSectorArea_eq_half_cross D k).symm

/-- Interior base angles `η_i, η_j` of the star triangle `(0, c'_k, c'_{k+1})`. -/
def starAngleLeft {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) : ℝ :=
  angle (vsub (0, 0) (scaledCenter D (D.boundary.owner k)))
    (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k)))
      (scaledCenter D (D.boundary.owner k)))

def starAngleRight {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) : ℝ :=
  angle (vsub (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (D.boundary.next k))))
    (vsub (0, 0) (scaledCenter D (D.boundary.owner (D.boundary.next k))))

/-- **Lemma B5 (star-triangle angle identity)**: `δ'_k + η_i^{(k)} + η_j^{(k)} = π`. -/
theorem lemma_B5_sector_angle_sum {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    scaledPolarGap D k + starAngleLeft D k + starAngleRight D k = Real.pi := by
  let a := scaledCenter D (D.boundary.owner k)
  let b := scaledCenter D (D.boundary.owner (D.boundary.next k))
  have hpos : 0 < cross a b := (lemma_B4_ccw_order D hU).2.1 k
  have hne : cross (vsub a (0, 0)) (vsub b (0, 0)) ≠ 0 := by
    have : vsub a (0, 0) = a := by ext <;> simp [vsub]
    have : vsub b (0, 0) = b := by ext <;> simp [vsub]
    simp_all [ne_of_gt]
  have htri := DiskCovering.Geometry.Basic.TriangleChordAngles.triangle_angle_sum hne
  have hv1 : vsub a (0, 0) = a := by ext <;> simp [vsub]
  have hv2 : vsub b (0, 0) = b := by ext <;> simp [vsub]
  rw [hv1, hv2] at htri
  have hgap : scaledPolarGap D k = angle a b := by
    unfold scaledPolarGap Geometry.Basic.SignedAngle.value
    simp [a, b, hpos.le]
  rw [hgap]
  dsimp [starAngleLeft, starAngleRight]
  rw [angle_symm (vsub (0, 0) a) (vsub b a), angle_symm (vsub a b) (vsub (0, 0) b)]
  linarith

/-- **Lemma B5 (total star-polygon interior angle sum)**:
`∑ k, (η_i^{(k)} + η_j^{(k)}) = (B - 2) π`. -/
theorem lemma_B5_total_star_angle_sum {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    (∑ k : Fin D.B, (starAngleLeft D k + starAngleRight D k)) =
      ((D.B : ℝ) - 2) * Real.pi := by
  have hsum : (∑ k : Fin D.B, (scaledPolarGap D k + (starAngleLeft D k + starAngleRight D k))) =
      (D.B : ℝ) * Real.pi := by
    calc
      _ = ∑ _k : Fin D.B, Real.pi := by
        refine Finset.sum_congr rfl fun k _ => ?_
        linarith [lemma_B5_sector_angle_sum D hU k]
      _ = (D.B : ℝ) * Real.pi := by simp
  rw [Finset.sum_add_distrib, (lemma_B4_ccw_order D hU).2.2.2] at hsum
  linarith

/-- **Lemma B5 (general subfamily directed-boundary telescoping)** via
`DirectedBoundary.actualDirectedBoundary_sum`. -/
theorem lemma_B5_subfamily_telescoping {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (S : Finset D.Face) (w : Fin D.m × Fin D.m → ℝ) (hw : ∀ e, w e.swap = -w e) :
    (∑ e ∈ actualDirectedBoundary S, w e) =
      ∑ f ∈ S, ∑ e ∈ f.positiveEdges, w e :=
  actualDirectedBoundary_sum D.distinct D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three S w hw

/-- **Lemma B6 (balanced boundary potential telescoping)**: any vertex potential
`φ` (such as radial potentials `φ₁ s_v + φ₂ s_v²`) telescopes to zero along
`actualDirectedBoundary S` for every face subfamily `S`. -/
theorem lemma_B6_potential_telescoping {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (S : Finset D.Face) (φ : Fin D.m → ℝ) :
    (∑ e ∈ actualDirectedBoundary S, (φ e.2 - φ e.1)) = 0 := by
  let Bset := actualDirectedBoundary S
  have hbal (v : Fin D.m) :
      (Bset.filter (fun e => e.1 = v)).card = (Bset.filter (fun e => e.2 = v)).card :=
    actualDirectedBoundary_balanced D.distinct D.prepared.general_position.no_three
      D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three S v
  have hsum_out : (∑ e ∈ Bset, φ e.1) =
      ∑ v : Fin D.m, ((Bset.filter (fun e => e.1 = v)).card : ℝ) * φ v := by
    calc
      ∑ e ∈ Bset, φ e.1 = ∑ e ∈ Bset, ∑ v : Fin D.m, if e.1 = v then φ v else 0 := by
        refine Finset.sum_congr rfl fun e _ => by simp
      _ = ∑ v : Fin D.m, ∑ e ∈ Bset, if e.1 = v then φ v else 0 := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun v _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsum_in : (∑ e ∈ Bset, φ e.2) =
      ∑ v : Fin D.m, ((Bset.filter (fun e => e.2 = v)).card : ℝ) * φ v := by
    calc
      ∑ e ∈ Bset, φ e.2 = ∑ e ∈ Bset, ∑ v : Fin D.m, if e.2 = v then φ v else 0 := by
        refine Finset.sum_congr rfl fun e _ => by simp
      _ = ∑ v : Fin D.m, ∑ e ∈ Bset, if e.2 = v then φ v else 0 := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun v _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, hsum_in, hsum_out]
  have heq : (∑ v : Fin D.m, ((Bset.filter (fun e => e.2 = v)).card : ℝ) * φ v) =
      ∑ v : Fin D.m, ((Bset.filter (fun e => e.1 = v)).card : ℝ) * φ v := by
    refine Finset.sum_congr rfl fun v _ => by rw [hbal v]
  linarith

/-- **Lemma B6 (zero-fan `g_v = 0` cancellation)**: when the flanking faces of a
zero-fan vertex `v` share a single boundary owner `O`, their opposite directed
`SO` edge weights and opposite-sign owner radial potentials cancel identically. -/
theorem lemma_B6_zero_fan_cancellation {m : ℕ} (w : Fin m × Fin m → ℝ)
    (hw : ∀ e, w e.swap = -w e) (φ : Fin m → ℝ) (v o : Fin m) :
    (w (v, o) + φ o) + (w (o, v) - φ o) = 0 := by
  have hswap : w (o, v) = -w (v, o) := hw (v, o)
  linarith

end
end DiskCovering.N30.Lower.Geometry.FixedScaleBridge
