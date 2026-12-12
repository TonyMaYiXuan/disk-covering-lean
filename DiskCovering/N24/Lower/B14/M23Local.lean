module

public import DiskCovering.N24.Lower.B14.M23
public import DiskCovering.N24.Lower.B13.OriginalTriangle
public import DiskCovering.N24.Lower.Minimality.B13OwnerArea
public import DiskCovering.Energy.SupportCapacity.PolarFrame
meta import DiskCovering.N24.Lower.B14.M23
meta import DiskCovering.N24.Lower.B13.OriginalTriangle
meta import DiskCovering.N24.Lower.Minimality.B13OwnerArea
meta import DiskCovering.Energy.SupportCapacity.PolarFrame

@[expose] public section

namespace DiskCovering.N24.Lower.B14.M23Local
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq sqNorm vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.N24.Lower.B14.M23Edge
open Minimality.B13OwnerArea B13.OriginalTriangle
noncomputable section
variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem scaleQ : DiskCovering.N24.Lower.B14.M23Edge.scale=(q0:ℝ) := by
  norm_num [DiskCovering.N24.Lower.B14.M23Edge.scale,comparisonRadius,comparisonQ,q0]
private theorem scale_pos : 0<DiskCovering.N24.Lower.B14.M23Edge.scale := by rw [scaleQ]; norm_num [q0]

private def fixed {a b : Point} (F : Frame DiskCovering.N24.Lower.B14.M23Edge.scale a b) : Frame (q0:ℝ) a b :=
  ⟨F.v,F.t,F.h,F.v_pos,F.t_pos,F.h_pos,F.ball,F.maximum.trans_eq scaleQ,F.wall,
    F.cross_eq,by rw [←scaleQ]; exact F.dot_eq,F.chord_eq⟩

private theorem rescaled_angle (i : Fin D.B) :
    DiskCovering.Geometry.Basic.SignedAngle.value (vsmul DiskCovering.N24.Lower.B14.M23Edge.scale (p D i))
      (vsmul DiskCovering.N24.Lower.B14.M23Edge.scale (p D (D.boundary.next i)))= gap D i := by
  have physical (j : Fin D.B) : 0<length (p D j) := by
    have h := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary j)
    linarith only [h,D.rho_half]
  have scaled (j : Fin D.B) : 0<length (vsmul DiskCovering.N24.Lower.B14.M23Edge.scale (p D j)) := by
    apply Real.sqrt_pos.mpr
    have e : sqNorm (vsmul DiskCovering.N24.Lower.B14.M23Edge.scale (p D j))=DiskCovering.N24.Lower.B14.M23Edge.scale^2*sqNorm (p D j) := by dsimp [sqNorm,vsmul]; ring
    rw [e]
    exact mul_pos (sq_pos_of_pos scale_pos) (Real.sqrt_pos.mp (physical j))
  rw [Energy.SupportCapacity.AngleIncrement.signed_value_eq_increment (scaled _) (scaled _),
    Energy.SupportCapacity.PolarFrame.increment_scale scale_pos.ne',←Energy.SupportCapacity.AngleIncrement.signed_value_eq_increment (physical _) (physical _)]
  rfl

private theorem rescaled_cross (a b : Point) :
    cross (vsmul DiskCovering.N24.Lower.B14.M23Edge.scale a) (vsmul DiskCovering.N24.Lower.B14.M23Edge.scale b)/2 =
    cross a b/2*DiskCovering.N24.Lower.B14.M23Edge.scale^2 := by dsimp [vsmul,cross]; ring

theorem sectors (hR : R≤comparisonRadius) (i : Fin D.B) :
    (167/25)*gap D i-480/1000 ≤ cross (p D i) (p D (D.boundary.next i))/2*DiskCovering.N24.Lower.B14.M23Edge.scale^2 ∧
    (366/25)*gap D i-3885/1000 ≤ cross (p D i) (p D (D.boundary.next i))/2*DiskCovering.N24.Lower.B14.M23Edge.scale^2 := by
  obtain ⟨F⟩ := actual_frame D (D.rho_lt.le.trans hR) i
  have H := grid_sound DiskCovering.N24.Lower.B14.M23.end_ok DiskCovering.N24.Lower.B14.M23.rows_ok (fixed F)
  rw [rescaled_angle,rescaled_cross] at H
  norm_num [shortIntercept,longIntercept,shortCost,longCost] at H
  constructor <;> linarith only [H.1,H.2.1]

theorem direct (hR : R≤comparisonRadius) (i : Fin D.B) (f : VoronoiFace D.center) (j : Fin D.m)
    (hj : j∈f.val) (h₀ : D.boundary.owner i∈f.val) (h₁ : D.boundary.owner (D.boundary.next i)∈f.val)
    (hj₀ : j≠D.boundary.owner i) (hj₁ : j≠D.boundary.owner (D.boundary.next i)) :
    (376687/50000)*gap D i-2482/1000 ≤
      cross (p D i) (p D (D.boundary.next i))/2*DiskCovering.N24.Lower.B14.M23Edge.scale^2-
      area f*DiskCovering.N24.Lower.B14.M23Edge.scale^2-(3/5)*corner f j := by
  let s : IncidentFace D.center j := ⟨f,hj⟩
  let x := D.boundary.owner i
  let y := D.boundary.owner (D.boundary.next i)
  have xy : x≠y := D.boundary.neighbor_labels_ne
    (by have := D.boundary.seven_le_count D.normalizedCover D.rho_half; omega) i
  have dist : (oppositeLength s)^2=sqDist (D.center x) (D.center y) := by
    have hs : f.val={j,other s 0,other s 1} := face_eq s
    have pair (u : Fin D.m) (ne : u≠j) (mem : u∈f.val) : u=other s 0 ∨ u=other s 1 := by
      rw [hs] at mem
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      exact mem.resolve_left ne
    have diss := other_distinct s
    obtain h|h := pair x hj₀.symm h₀ <;> obtain k|k := pair y hj₁.symm h₁
    · exact (xy (h.trans k.symm)).elim
    · rw [oppositeLength,←h,←k,length_sq]; dsimp [vsub,sqNorm,sqDist]
    · rw [oppositeLength,←h,←k,length_sq]; dsimp [vsub,sqNorm,sqDist]; ring
    · exact (xy (h.trans k.symm)).elim
  have hr := D.rho_lt.le.trans hR
  obtain ⟨F⟩ := actual_frame D hr i
  have Fs : F.v = oppositeLength s*DiskCovering.N24.Lower.B14.M23Edge.scale/2 := by
    have ch := F.chord_eq
    rw [DiskCovering.Geometry.CentralPatch.DiskRayCone.sqDist_smul,←dist] at ch
    apply (sq_eq_sq₀ F.v_pos.le (div_nonneg (mul_nonneg (length_nonneg _) scale_pos.le) (by norm_num))).mp
    change F.v^2 = (oppositeLength s * DiskCovering.N24.Lower.B14.M23Edge.scale / 2)^2
    linear_combination -ch / 4
  have H := (grid_sound DiskCovering.N24.Lower.B14.M23.end_ok DiskCovering.N24.Lower.B14.M23.rows_ok (fixed F)).2.2
  change ∀ A θ : ℝ, 0<θ → θ<Real.pi → 0≤A → F.v≤Real.sin θ → A≤Real.sin θ*(1+Real.cos θ) →
      A*(1-Real.cos θ)≤F.v^2*Real.sin θ → (directIntercept:ℝ)≤
      cross _ _/2-(directCost:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value _ _-A-(3/5)*θ at H
  rw [rescaled_angle,rescaled_cross,Fs] at H
  obtain ⟨hp,hπ,vc,ac,cc⟩ := face_profile D s hr
  let A := area f*DiskCovering.N24.Lower.B14.M23Edge.scale^2
  let v := oppositeLength s*DiskCovering.N24.Lower.B14.M23Edge.scale/2
  let θ := faceAngle s
  have Aupper : 0≤Real.sin θ*(1+Real.cos θ) := mul_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi hp.le hπ.le) (by linarith [Real.neg_one_le_cos θ])
  have Cupper : 0≤v^2*Real.sin θ := mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hp.le hπ.le)
  have e : corner f j=θ := dite_eq_left hj
  rw [e]
  by_cases ha : 0≤A
  · have hd := H A θ hp hπ ha vc ac cc
    norm_num [directIntercept,directCost] at hd
    linarith only [hd]
  · have hd := H 0 θ hp hπ le_rfl vc Aupper (by simpa using Cupper)
    norm_num [directIntercept,directCost] at hd
    have hn : A≤0 := le_of_not_ge ha
    linarith only [hd,hn]

private def supportAngle : ℚ := 8247933/10000000
private theorem sin_tangent_check : DiskCovering.Exact.Interval.RationalTrig.checkSinRadian supportAngle
    (734407508/1000000000) (734407510/1000000000)=true := by native_decide
private theorem cos_tangent_check : DiskCovering.Exact.Interval.RationalTrig.checkCosRadian supportAngle
    (678708781/1000000000) (678708784/1000000000)=true := by native_decide

/-- Tangency at a rational angle near the maximizer of height(t)−3t/5.
The derivative mismatch is bounded on the full physical angle interval. -/
theorem iio_height {θ : ℝ} (hθ : θ∈Set.Icc (0:ℝ) Real.pi) :
    height θ-(3/5)*θ ≤ 738/1000 := by
  let a : ℝ := (supportAngle:ℝ)
  have ha : a∈Set.Icc (0:ℝ) (Real.pi/3) := by
    norm_num [a,supportAngle]; linarith [Real.pi_gt_three]
  have ct := DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ cos_tangent_check
  have st := DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ sin_tangent_check
  change _≤Real.cos a ∧ Real.cos a≤_ at ct
  change _≤Real.sin a ∧ Real.sin a≤_ at st
  norm_num at ct st
  have low : (5999999/10000000:ℝ)≤DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤678708781/1000000000) ct.1 2
    unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.slope; nlinarith only [h,ct.1]
  have up : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a≤6000001/10000000 := by
    have h := pow_le_pow_left₀ (by linarith [ct.1] : 0≤Real.cos a) ct.2 2
    unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.slope; nlinarith only [h,ct.2]
  have hs := mul_le_mul st.2 (add_le_add (le_refl (1 : ℝ)) ct.2)
    (show 0≤1+Real.cos a by linarith only [ct.1]) (by norm_num)
  have tight := supporting ha hθ
  have L := mul_le_mul_of_nonneg_right low ha.1
  have H := mul_le_mul_of_nonneg_right up hθ.1
  dsimp [height] at tight ⊢
  have ar : a=8247933/10000000 := by norm_num [a,supportAngle]
  nlinarith only [tight,hs,L,H,ar,hθ.2,Real.pi_lt_d20]

theorem inner (hR : R≤comparisonRadius) (f : VoronoiFace D.center) (j : Fin D.m) (hj : j∈f.val) :
    area f*DiskCovering.N24.Lower.B14.M23Edge.scale^2-(3/5)*corner f j ≤ 738/1000 := by
  let s : IncidentFace D.center j := ⟨f,hj⟩
  obtain ⟨hp,hπ,_,ac,_⟩ := face_profile D s (D.rho_lt.le.trans hR)
  have bound := iio_height ⟨hp.le,hπ.le⟩
  rw [corner,dite_eq_left hj]
  change area f * DiskCovering.N24.Lower.B14.M23Edge.scale^2 ≤ height (faceAngle s) at ac
  change area f * DiskCovering.N24.Lower.B14.M23Edge.scale^2 - (3/5) * faceAngle s ≤ _
  linarith only [ac, bound]

end
end DiskCovering.N24.Lower.B14.M23Local
