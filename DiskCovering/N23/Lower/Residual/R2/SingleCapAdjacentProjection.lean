module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapOriginalFan
public import DiskCovering.N23.Lower.Residual.R2.SingleCapWindowAngles
public import DiskCovering.N23.Lower.Geometry.AdjacentFanProjection

@[expose] public section

/-! The half-chord projection uses the first and last anchors of the
actual seven-owner block, the two actual shallow centers, and their
one original OII witness. Their complete lift difference is the sum
of all seven original arcs. -/
namespace DiskCovering.N23.Lower.Residual.R2.SingleCapWindow
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open Classification.StrictVoronoiCover.OriginEarStar DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {P : D.B15Ear} {F : SingleCapFrame P}
  (W : SingleCapWindow F true)

theorem first_anchor_shallow :
    sqDist (boundaryPoint (W.originalTurn 0))
      (D.ownerArcPoint (D.center (D.centralBoundary.vertex (F.rimIndex (start W.rev)))))≤(3*U)^2 := by
  have hs:=W.original_left_rod 0
  change sqNorm (vsub (boundaryPoint (W.originalTurn 0))
    (D.ownerArcPoint (D.center (D.boundary.owner (W.originalOwner 0)))))≤U^2 at hs
  have ha:=length_le_of_sq_le U_pos.le hs
  have ho : W.originalOwner 0∈D.fanOwners F.outside (F.rimIndex (start W.rev)) := by
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,(W.originalOwner_left (0 : Fin 4)).symm⟩
  have hc:=D.fanOwners_close F.outside (F.rimIndex (start W.rev)) _ ho
  have hc' : length (vsub (D.ownerArcPoint (D.center (D.boundary.owner (W.originalOwner 0))))
      (D.ownerArcPoint (D.center (D.centralBoundary.vertex (F.rimIndex (start W.rev))))))≤2*U := by
    rw [D.ownerArcPoint_distance]
    linarith only [hc,D.rho_lt]
  have htri:=length_vsub_triangle (boundaryPoint (W.originalTurn 0))
    (D.ownerArcPoint (D.center (D.boundary.owner (W.originalOwner 0))))
    (D.ownerArcPoint (D.center (D.centralBoundary.vertex (F.rimIndex (start W.rev)))))
  have hl : length (vsub (boundaryPoint (W.originalTurn 0))
      (D.ownerArcPoint (D.center (D.centralBoundary.vertex (F.rimIndex (start W.rev))))))≤3*U := by
    linarith only [ha,hc',htri]
  have hsq:=(sq_le_sq₀ (length_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ)≤3) U_pos.le)).mpr hl
  rwa [length_sq] at hsq

theorem last_anchor_shallow :
    sqDist (boundaryPoint (W.originalTurn 7))
      (D.ownerArcPoint (D.center (D.centralBoundary.vertex
        (F.rimIndex (finRotate 7 (start W.rev))))))≤(3*U)^2 := by
  have hs:=W.original_right_rod 6
  change sqNorm (vsub (boundaryPoint (W.originalTurn 7))
    (D.ownerArcPoint (D.center (D.boundary.owner (W.originalOwner 6)))))≤U^2 at hs
  have ha:=length_le_of_sq_le U_pos.le hs
  have ho : W.originalOwner 6∈D.fanOwners F.outside (F.rimIndex (finRotate 7 (start W.rev))) := by
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,(W.originalOwner_right (3 : Fin 4)).symm⟩
  have hc:=D.fanOwners_close F.outside (F.rimIndex (finRotate 7 (start W.rev))) _ ho
  have hc' : length (vsub (D.ownerArcPoint (D.center (D.boundary.owner (W.originalOwner 6))))
      (D.ownerArcPoint (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 (start W.rev)))))))≤2*U := by
    rw [D.ownerArcPoint_distance]
    linarith only [hc,D.rho_lt]
  have htri:=length_vsub_triangle (boundaryPoint (W.originalTurn 7))
    (D.ownerArcPoint (D.center (D.boundary.owner (W.originalOwner 6))))
    (D.ownerArcPoint (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 (start W.rev))))))
  have hl : length (vsub (boundaryPoint (W.originalTurn 7))
      (D.ownerArcPoint (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 (start W.rev)))))))≤3*U := by
    linarith only [ha,hc',htri]
  have hsq:=(sq_le_sq₀ (length_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ)≤3) U_pos.le)).mpr hl
  rwa [length_sq] at hsq

theorem adjacent_projection_price (he : F.rootMask=rootMask W.rev 0)
    (hδ : (401/1000 : ℝ)≤W.mass) :
    W.mass≤(199219/500000 : ℝ)-(29339/1000000)*(radialT U (W.arc 2)-1)+
      (212423/1000000)*W.phase 2 := by
  let i:=F.rimIndex (start W.rev)
  let w:=D.ownerArcPoint (D.witness (D.centralBoundary.outsideFace i))
  have hindex : W.index 2=start W.rev := middle W.rev
  have hn : ¬F.IsPort (start W.rev) := by simpa only [hindex] using W.no_ports he 2
  have hp : W.phase 2∈Set.Icc (0 : ℝ) (1/2) := by
    simpa only [phase,hindex] using F.normal_phase_mem (start W.rev) hn
  have hrad : U*(radialT U (W.arc 2)-1)≤length w := by
    dsimp only [w]
    rw [arc_point_length]
    simpa only [arc,hindex,i] using
      D.support_witness_shadow_radius_at i (F.arcAt_radial (start W.rev))
  have hrod₀ : sqDist w (D.ownerArcPoint (D.center (D.centralBoundary.vertex i)))≤U^2 := by
    dsimp only [w]
    rw [show sqDist (D.ownerArcPoint _) (D.ownerArcPoint _)=sqDist _ _ from
      DiskCovering.Geometry.Radial.BoundaryPhase.sqDist_rotatePoint _ _ _]
    apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  have hrod₁ : sqDist w (D.ownerArcPoint (D.center (D.centralBoundary.vertex
      (F.rimIndex (finRotate 7 (start W.rev))))))≤U^2 := by
    dsimp only [w]
    rw [show sqDist (D.ownerArcPoint _) (D.ownerArcPoint _)=sqDist _ _ from
      DiskCovering.Geometry.Radial.BoundaryPhase.sqDist_rotatePoint _ _ _]
    apply D.witness_rod_upper
    rw [D.support_face_vertices]
    rw [F.rimIndex_next]
    simp
  have hchord : edgeLength
      (D.ownerArcPoint (D.center (D.centralBoundary.vertex i)))
      (D.ownerArcPoint (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 (start W.rev))))))=
      2*U*Real.sin (Real.pi*W.phase 2) := by
    rw [edgeLength,D.ownerArcPoint_distance]
    simpa only [phase,hindex,i,edgeLength] using F.normal_chord (start W.rev) hn
  have hspan : W.originalTurn 7-W.originalTurn 0∈Set.Icc (401/1000 : ℝ) (21/50) := by
    rw [←W.mass_original_span]
    exact ⟨hδ,W.adjacent_mass_le⟩
  have h:=DiskCovering.N23.Lower.Geometry.AdjacentFanProjection.projection hspan hp hrad
    W.first_anchor_shallow W.last_anchor_shallow hrod₀ hrod₁ hchord
  rw [←W.mass_original_span] at h
  have ht:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial (W.arc_physical 2)
  exact DiskCovering.N23.Lower.Geometry.SingleCapSpan.projection_price ⟨hδ,W.adjacent_mass_le⟩ hp
    (by linarith only [ht.2.2.1]) h

end
end DiskCovering.N23.Lower.Residual.R2.SingleCapWindow
