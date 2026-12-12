module

public import DiskCovering.N26.Lower.Classification.BranchGeometry
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Basic (cross)
open Geometry.Radial (RadialStrictVoronoiCover)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiPositiveStar
open scoped Classical BigOperators
noncomputable section

theorem face_area_le {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : VoronoiFace D.center) :
    Geometry.UnitDiskVoronoi.VoronoiStarArea.area f ≤ Geometry.UnitDiskVoronoi.VoronoiStarArea.A * D.rho^2 := by
  let t : IncidentFace D.center (f.labels 0) := ⟨f, f.labels_mem 0⟩
  have ht := Geometry.Basic.VectorAngle.angle_pos_lt_pi_of_cross_ne (face_cross_ne D.normalizedCover t)
  have hs := Geometry.UnitDiskVoronoi.VoronoiStarArea.supporting (a := Real.pi/3) (x := faceAngle t)
    ⟨by positivity, le_rfl⟩ ⟨ht.1.le, ht.2.le⟩
  have hz : Geometry.UnitDiskVoronoi.VoronoiStarArea.slope (Real.pi/3) = 0 := by
    norm_num [Geometry.UnitDiskVoronoi.VoronoiStarArea.slope, Real.cos_pi_div_three]
  have ha : Geometry.UnitDiskVoronoi.VoronoiStarArea.height (Real.pi/3) = Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
    rw [Geometry.UnitDiskVoronoi.VoronoiStarArea.height, Geometry.UnitDiskVoronoi.VoronoiStarArea.A, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  rw [hz, zero_mul, add_zero, ha] at hs
  calc
    Geometry.UnitDiskVoronoi.VoronoiStarArea.area f ≤ |cross (ray₀ t) (ray₁ t)|/2 :=
      Geometry.UnitDiskVoronoi.VoronoiStarArea.area_at_site D.normalizedCover t
    _ ≤ D.rho^2 * Geometry.UnitDiskVoronoi.VoronoiStarArea.height (faceAngle t) := Geometry.UnitDiskVoronoi.VoronoiStarArea.one_triangle D.normalizedCover t
    _ ≤ D.rho^2 * Geometry.UnitDiskVoronoi.VoronoiStarArea.A := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := mul_comm _ _

def ownerArea {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℝ :=
  ∑ e ∈ Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary, cross (D.center e.1) (D.center e.2)/2

theorem complement_budget {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (hm : D.m = 26) (cap : R ≤ workingUpper) (F : Finset (VoronoiFace D.center)) :
    ownerArea D - ∑ f ∈ F, Geometry.UnitDiskVoronoi.VoronoiStarArea.area f ≤
      ((50-D.B-F.card : ℕ) : ℝ)*(1299038106/1000000000)*workingUpper^2 := by
  have sq : D.rho^2 ≤ workingUpper^2 := by
    nlinarith [D.radius_nonneg, D.rho_lt.trans_le cap,
      mul_self_le_mul_self D.radius_nonneg (D.rho_lt.trans_le cap).le]
  have rt : Real.sqrt 3 ≤ (1732050808:ℝ)/1000000000 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  have coeff : Geometry.UnitDiskVoronoi.VoronoiStarArea.A ≤ (1299038106:ℝ)/1000000000 := by
    dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.A]
    linarith
  have per (f : VoronoiFace D.center) : Geometry.UnitDiskVoronoi.VoronoiStarArea.area f ≤
      (1299038106:ℝ)/1000000000 * workingUpper^2 :=
    (face_area_le D f).trans (mul_le_mul coeff sq (sq_nonneg _) (by norm_num))
  have sum_le := Finset.sum_le_sum (s := (Finset.univ \ F)) (fun f _ => per f)
  have total := DiskCovering.N26.Lower.Minimality.owner_shoelace_eq_faces D.boundary D.normalizedCover D.rho_half
  have split := Finset.sum_sdiff (f := Geometry.UnitDiskVoronoi.VoronoiStarArea.area) (Finset.subset_univ F)
  have count : Fintype.card (VoronoiFace D.center) = (voronoiFaces D.center).card := by
    change Fintype.card {f // f ∈ voronoiFaces D.center} = _
    simp
  have all_faces := Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  have hc : (Finset.univ \ F).card = 50 - D.B - F.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, count]
    change (voronoiFaces D.center).card+D.B+2=2*D.m at all_faces
    omega
  rw [Finset.sum_const, nsmul_eq_mul, hc] at sum_le
  unfold ownerArea
  rw [total]
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fourteen_trig : Exact.Interval.RationalTrig.checkSinTurn (1/14) (4338837/10000000) 1 = true ∧
    Exact.Interval.RationalTrig.checkCosTurn (1/14) 0 (9009689/10000000) = true := by decide +kernel

theorem fourteen_floor {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (hR : R ≤ workingUpper) (hb : D.B = 14) : (37304:ℝ)/10000 ≤ pinObjective D := by
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ fourteen_trig.1).1
  have hc := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ fourteen_trig.2).2
  push_cast at hs hc
  have arg : 2*Real.pi*(1/14 : ℝ) = 2*Real.pi/14 := by ring
  rw [arg] at hs hc
  linarith [fourteen_pin_lower D hR hb]

end
end DiskCovering.N26.Lower.Classification
