module

public import DiskCovering.N23.Lower.Classification.R1EarTriangles
public import DiskCovering.N23.Lower.Classification.RimBridgeEnergy

@[expose] public section

/-! The shared-edge constraints for the actual shallow ears of R1. The
root-side and ear-side witnesses have the same two physical endpoints.
These inequalities supplement the complete original rim budget; they do
not replace a shallow third vertex on a rim edge by the deep site. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (shared_edge_energy)
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem r1_origin_eq_centralRoot (hz : D.centralDeep.card=1) : S.site=D.centralRoot.val := by
  have hs := S.central_deep
  rw [D.unique_deep hz] at hs
  exact Finset.mem_singleton.mp hs

theorem r1_rootDegree_eq_star (hz : D.centralDeep.card=1) :
    D.rootDegree=Fintype.card (Face D S) := by
  change (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center D.centralRoot.val).card=
    Fintype.card (Face D S)
  rw [←r1_origin_eq_centralRoot D S hz]
  exact (incident_card_eq_neighbor_card D.normalizedCover
    (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp S.interior)).symm

def earChordEnergy (f : PatchFace D S) : ℝ :=
  sqDist (D.center (other f.val 0)) (D.center (other f.val 1))+
    (max (length (vsub (D.center S.site) (D.center (earVertex D S f)))-2*D.rho) 0)^2

theorem ear_chord_energy (f : PatchFace D S) : earChordEnergy D S f≤4*D.rho^2 :=
  (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.shared_edge_energy D) f.val.val (partner D S f).val
    (other_mem f.val 0) (other_mem f.val 1) f.val.property
    (partner_left D S f) (partner_right D S f) (earVertex_spec D S f).1

theorem ear_chord_energy_sum :
    (∑ f : PatchFace D S,earChordEnergy D S f)≤
      4*(Fintype.card (PatchFace D S) : ℝ)*D.rho^2 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => ear_chord_energy D S f)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc,mul_left_comm] using h

/-- Every direction price is global. In particular a later finite
certificate may choose one price per actual ear, while keeping the common
deep variable and each distinct ear vertex in the resulting linear form. -/
theorem ear_chord_direction_price (f : PatchFace D S) {e : Point} {p : ℝ}
    (he : sqNorm e≤1) (hp : 0≤p) :
    sqDist (D.center (other f.val 0)) (D.center (other f.val 1))+
      2*p*dot e (vsub (D.center S.site) (D.center (earVertex D S f)))-
      4*p*D.rho-p^2≤4*D.rho^2 := by
  have h := ear_chord_energy D S f
  have hbp := DiskCovering.N23.Lower.Geometry.SharedEdgeBridge.bridge_direction_price
    (s:=D.center S.site) (t:=D.center (earVertex D S f)) (r:=D.rho) he hp
  dsimp only [earChordEnergy] at h
  linarith only [h,hbp]

/-- The original eight rim bridges and the p true patch chords are
simultaneous constraints on a single configuration. The right-hand side
is exactly four times the number of these original shared edges. -/
theorem r1_rim_and_ear_energy (hs : D.centralShell.card=8) :
    (∑ i : Fin D.centralBoundary.size,
      (sqDist (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))+
      (max (length (vsub (D.center (D.rimInsideThird i))
        (D.center (D.boundary.owner (D.supportOwner i))))-2*D.rho) 0)^2))+
      (∑ f : PatchFace D S,earChordEnergy D S f)≤
        4*(8+(Fintype.card (PatchFace D S) : ℝ))*D.rho^2 := by
  have hr := D.rim_bridge_energy_sum
  rw [hs] at hr
  have he := ear_chord_energy_sum D S
  norm_num only [Nat.cast_ofNat] at hr
  nlinarith only [hr,he]

/-- The no-ear alternative is precisely the full eight-wheel of the
same actual central root, so the generic wheel budget applies directly. -/
theorem r1_no_patch_is_eight_wheel (_hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hfull : Fintype.card (Charge D S)=8)
    (hp : Fintype.card (PatchFace D S)=0) : D.rootDegree=8 := by
  have hsplit := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hsplit
  have hc := charge_card D S
  rw [r1_rootDegree_eq_star D S hz]
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
