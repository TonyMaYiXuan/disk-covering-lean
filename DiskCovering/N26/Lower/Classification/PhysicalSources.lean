module

public import DiskCovering.N26.Lower.Classification.BoundaryCount
public import DiskCovering.N26.Lower.Minimality.RimFaces
public import DiskCovering.N26.Lower.Minimality.InnerPrices
public import DiskCovering.N26.Lower.Minimality.EndpointPrices
public import DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar
public import DiskCovering.Geometry.CentralPatch.EightShellCore
public import DiskCovering.Proof.Obstruction.SixDiskObstruction
public import DiskCovering.Energy.Analytic.CircleAnchorArea

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Basic (cross)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchIncidence Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- The object used by the area checker is the polygon of the original switches in
counterclockwise order. Take the initial endpoint of each owner's closed arc. -/
def startPin (i : Fin D.B) : Point := boundaryPoint (D.boundary.turns i.castSucc)

theorem startPin_next (i : Fin D.B) :
    startPin D (D.boundary.next i) = boundaryPoint (D.boundary.turns i.succ) :=
  (D.boundary.switch_eq_next_start i).symm

theorem pin_area :
    Energy.Analytic.CircleAnchorArea.area D.boundary.next (startPin D) =
      (1/2) * ∑ i, Real.sin (2 * D.halfArc i) := by
  apply Energy.Analytic.CircleAnchorArea.area_eq_sin _ (fun i => 2*Real.pi*D.boundary.turns i.castSucc)
  · intro i
    rfl
  · intro i
    have hp := startPin_next D i
    have hc := congrArg Prod.fst hp
    have hs := congrArg Prod.snd hp
    change Real.cos (2*Real.pi*D.boundary.turns (D.boundary.next i).castSucc) =
      Real.cos (2*Real.pi*D.boundary.turns i.succ) at hc
    change Real.sin (2*Real.pi*D.boundary.turns (D.boundary.next i).castSucc) =
      Real.sin (2*Real.pi*D.boundary.turns i.succ) at hs
    rw [Real.sin_sub,hc,hs,← Real.sin_sub]
    congr 1
    rw [(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
    unfold Energy.Analytic.RadialStrictVoronoiCover.arc
    ring

theorem pin_area_lower {g δ : ℝ} (k : ℕ) (hg : 0 ≤ g)
    (cap : ∀ i, 2 * D.halfArc i ≤ g)
    (lo : (k : ℝ)*g+δ ≤ 2*Real.pi)
    (hi : 2*Real.pi+δ ≤ ((k+1 : ℕ) : ℝ)*g) :
    (2*Real.pi*(1-g^2/6))/2 + g^2*δ/16 ≤ Energy.Analytic.CircleAnchorArea.area D.boundary.next (startPin D) := by
  rw [pin_area]
  apply Energy.Analytic.CircleAnchorArea.sineArea_lower _ k hg (fun i => ⟨by linarith [D.halfArc_pos i],cap i⟩) _ lo hi
  rw [← Finset.mul_sum, D.halfArc_sum]

/-- The directed ear used in a window and its opposite face are distinct
faces in the same original diagram. Both share the same chord endpoints. -/
theorem original_ear {i : Fin D.B} (cap : R ≤ workingUpper)
    (chord : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next (D.boundary.next i)))
      (D.boundary.owner i)) :
    ∃ ear back : VoronoiFace D.center, ear ≠ back ∧
      ear.val = {D.boundary.owner i, D.boundary.owner (D.boundary.next i),
        D.boundary.owner (D.boundary.next (D.boundary.next i))} ∧
      (D.boundary.owner i, D.boundary.owner (D.boundary.next (D.boundary.next i))) ∈
        directedEdges (positiveTriangle back) :=
  Geometry.UnitDiskVoronoi.OriginalOwnerEar.exists_faces D.boundary D.normalizedCover D.rho_half D.normalizedCover
    D.prepared.private_points (by
      have hcount := fourteen_le_boundary D cap
      change 14 ≤ D.boundary.count at hcount
      omega) i chord

/-- The signed fan area and the loss bound charge the same incident faces. -/
theorem star_loss {z : Fin D.m} (hz : z ∉ unitBoundaryCells D.center)
    {k : ℕ} (hk : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card = k) (h8 : 8 ≤ k) :
    ∃ v : Fin k → Fin D.m,
      (∀ i, sqDist (D.center (v i)) (D.center (v (finRotate k i))) ≤ 4 * D.rho^2) ∧
      (∑ f : IncidentFace D.center z, Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val) =
        (∑ i, cross (D.center (v i)) (D.center (v (finRotate k i))))/2 ∧
      (7354/10000 : ℝ)*D.rho^2 ≤
        ∑ f : IncidentFace D.center z, (Geometry.UnitDiskVoronoi.VoronoiStarArea.A*D.rho^2 - Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val) := by
  obtain ⟨v, hv, ha⟩ := Geometry.UnitDiskVoronoi.VoronoiFullStar.link_area D.normalizedCover hz hk
  exact ⟨v,hv,ha,Geometry.UnitDiskVoronoi.VoronoiStarArea.eight_le_loss D.normalizedCover hz (hk.symm ▸ h8)⟩

/-- A budget of 26 sites with 16 owners leaves exactly ten interior sites.
On the eight-rim branch, containment of those ten sites in the original root
block gives the cardinality required by the common double-deep theorem. -/
theorem sixteen_deep_degree_sum {D : RadialStrictVoronoiCover 26 R} (hm : D.m = 26)
    (hb : D.B = 16) {root : InteriorVertex D.center} (data : Data D.center (originalBlock root))
    (whole : originalBlock root = Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center)
    (short : ∀ {i j : Fin data.size}, VoronoiAdjacent D.center (data.vertex i) (data.vertex j) →
      j = finRotate data.size i ∨ i = finRotate data.size j)
    (hd : root.val ∉ shellSites D.center) (h8 : data.size = 8)
    {a b : Fin D.m} (hab : a ≠ b) (pair : deepSites D.center = {a,b}) :
    (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center a).card +
      (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center b).card = 12 := by
  have ten : (originalBlock root).card = 10 := by
    rw [whole]
    have hc : D.B + (Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center).card = D.m :=
      (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    omega
  apply Geometry.CentralPatch.EightShellCore.degree_sum data D.normalizedCover short hd _ ten h8 hab pair
  rw [whole]
  exact Finset.sdiff_subset

/-- Six disks cannot cover a rescaled central disk at radius 13/25.
This lemma charges only the selected interior sites, at their actual scale. -/
theorem seven_in_central_disk {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1)
    (margin : L+2*D.rho < 1) (scale : D.rho/L ≤ 13/25) :
    7 ≤ (Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center).card :=
  Proof.Obstruction.SixDiskObstruction.seven_le_of_cover (central_cover D.covering hL0 hL1 margin) scale

end
end DiskCovering.N26.Lower.Classification
