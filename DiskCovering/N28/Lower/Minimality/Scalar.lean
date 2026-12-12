module

public import DiskCovering.N28.Lower.Classification.B14
public import DiskCovering.N28.Lower.Classification.OwnerWindow
public import DiskCovering.Proof.StrictCompetitor
meta import DiskCovering.N28.Lower.Classification.B14
meta import DiskCovering.N28.Lower.Classification.OwnerWindow

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Scalar
open Root (upperRadius upperRadiusQ)
open DiskCovering.Proof (NoStrictCover)

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Energy.SupportCapacity Classification.OwnerConvexity
noncomputable section

private theorem nonpos_gap {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (r : ℚ) (hn : NormalizedCover c (r : ℝ)) (hr : 0 < r)
    (hs : (r:ℝ) ≤ 1/4) (h17 : 17*(r:ℝ)^2 ≤ 1) {F : ℕ}
    (hF : (voronoiFaces c).card ≤ F) :
    Classification.OwnerArea.gap r (1/(C.count:ℚ)) ((C.count:ℚ)/2) (3*(F:ℚ)/4) ≤ 0 := by
  have hr' : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr
  have H := Classification.OwnerJensen.area_le_faces C hn hr' h17 hs
  have hf : ((voronoiFaces c).card:ℝ) ≤ (F:ℝ) := by exact_mod_cast hF
  have HH := H.trans (mul_le_mul_of_nonneg_right hf (by positivity))
  rw [Classification.OwnerArea.gap_eq _ _ _ _ hr]
  push_cast
  linarith only [HH]

/-- Every covering by at most 26 sites fails below the working comparison
ceiling. There are at most 16 owners; only B=15,16 need new scalar rows. -/
theorem no_small_cover {n : ℕ} (hn26 : n ≤ 26) : NoStrictCover n upperRadius := by
  intro c r hc hr
  obtain ⟨σ,d,_,hσ,hcov,hn⟩ := strict_cover_has_fixed_radial_general_position hc hr
    (by norm_num [upperRadius,upperRadiusQ])
  have hhalf : upperRadius < 1/2 := by norm_num [upperRadius,upperRadiusQ]
  obtain ⟨C⟩ := boundaryCycle_exists hn hhalf
  have hw := Classification.OwnerWindow.owner_window C hn hcov hσ
  have hcard := Geometry.Radial.BoundaryFaceOrientation.face_count C hn hhalf
  have H (F : ℕ) (hF : (voronoiFaces d).card ≤ F) := nonpos_gap C upperRadiusQ hn
    (by norm_num [upperRadiusQ]) (by norm_num [upperRadiusQ]) (by norm_num [upperRadiusQ]) hF
  have har : C.count=14 ∨ C.count=15 ∨ C.count=16 := by omega
  rcases har with hb|hb|hb
  · exact Classification.B14.exclude (by omega) C hn hb
  · have h := H 35 (by omega)
    rw [hb] at h
    norm_num at h
    linarith [Classification.OwnerArea.gap_15_n26]
  · have h := H 34 (by omega)
    rw [hb] at h
    norm_num at h
    linarith [Classification.OwnerArea.gap_16_n26]

private theorem fourteen_budget : 14*Real.arcsin (437/2000:ℝ) < Real.pi := by
  have htrig : Exact.Interval.RationalTrig50.checkSmallSinPi (1/14) ⟨22252/100000,22253/100000⟩ = true := by
    native_decide
  have h := Classification.OwnerWindow.asin_lt_phase (x := (437/2000:ℝ)) (by norm_num)
    (by norm_num) htrig (by norm_num)
  norm_num at h
  linarith

/-- Below 437/2000 a separately normalized cover has at least 15 owners.
Its own Voronoi faces supply the four regular-polygon area contradictions. -/
theorem critical_floor {n : ℕ} (hn28 : n ≤ 28) : NoStrictCover n (437/2000:ℝ) := by
  intro c r hc hr
  obtain ⟨σ,d,_,hσ,hcov,hn⟩ := strict_cover_has_fixed_radial_general_position hc hr
    (by norm_num)
  obtain ⟨C⟩ := boundaryCycle_exists hn (by norm_num)
  have hlo := Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity.boundary_count_gt C hn (by norm_num) 14
    (by simpa using fourteen_budget)
  have hu : σ < upperRadius := hσ.trans (by norm_num [upperRadius,upperRadiusQ])
  have hhi := Classification.OwnerWindow.boundary_upper hcov hu
  rw [← C.count_eq_boundary_card] at hhi
  have he := Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num)
  have H (F : ℕ) (hF : (voronoiFaces d).card ≤ F) := nonpos_gap C (437/2000) (by simpa using hn)
    (by norm_num) (by norm_num) (by norm_num) hF
  have har : C.count=15 ∨ C.count=16 ∨ C.count=17 ∨ C.count=18 := by omega
  rcases har with hb|hb|hb|hb
  · have h := H 39 (by omega)
    rw [hb] at h
    norm_num at h
    linarith [Classification.OwnerArea.gap_15]
  · have h := H 38 (by omega)
    rw [hb] at h
    norm_num at h
    linarith [Classification.OwnerArea.gap_16]
  · have h := H 37 (by omega)
    rw [hb] at h
    norm_num at h
    linarith [Classification.OwnerArea.gap_17]
  · have h := H 36 (by omega)
    rw [hb] at h
    norm_num at h
    linarith [Classification.OwnerArea.gap_18]

end
end DiskCovering.N28.Lower.Minimality.Scalar
