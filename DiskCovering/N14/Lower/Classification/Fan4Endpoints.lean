module

public import DiskCovering.N14.Lower.Classification.OwnerFootprint
public import DiskCovering.Geometry.Basic.EndpointMidpoint
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle

@[expose] public section

/-! Actual producers for the Fan4 EndpointMidpoint.midpoint obstruction. The two endpoint
owners each retain both of their own boundary anchors, and both owners are
joined to the same actual inner label through actual Voronoi faces. -/
namespace DiskCovering.N14.Lower.Classification.Fan4Endpoints
open DiskCovering.Geometry.Basic (length length_le_of_sq_le vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.EndpointMidpoint
noncomputable section
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

def arcMidpoint (i : Fin D.boundaryCount) : Point :=
  DiskCovering.Geometry.Basic.EndpointMidpoint.midpoint (D.cycle.turns i.castSucc) (D.cycle.turns i.succ)

theorem owner_lens (hρ : ρ<radiusMajorant) (i : Fin D.boundaryCount) :
    length (vsub (arcMidpoint D i) (D.prepared.center (D.cycle.owner i)))≤
      slack radiusMajorant (D.responsibility i) := by
  have hs : ρ^2≤radiusMajorant^2 := pow_le_pow_left₀ D.prepared.cover.1 hρ.le 2
  exact lens _ _ radiusMajorant _
    ((cell_distance_le D.prepared.cover (D.cycle.arc_endpoints i).1).trans hs)
    ((cell_distance_le D.prepared.cover (D.cycle.arc_endpoints i).2).trans hs)

theorem owner_near_inner (i : Fin D.boundaryCount) (x : Fin D.prepared.m)
    (f : D.prepared.toPreparedCover.Face)
    (hi : D.cycle.owner i∈f.val) (hx : x∈f.val) :
    length (vsub (D.prepared.center (D.cycle.owner i)) (D.prepared.center x))≤2*ρ := by
  have hi' : sqDist (D.prepared.center (D.cycle.owner i))
      (D.prepared.toPreparedCover.faceWitness f)≤ρ^2 := by
    convert D.actual_face_rods f hi using 1; unfold sqDist; ring
  have hx' : sqDist (D.prepared.center x)
      (D.prepared.toPreparedCover.faceWitness f)≤ρ^2 := by
    convert D.actual_face_rods f hx using 1; unfold sqDist; ring
  have hdist := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hi' hx'
  apply length_le_of_sq_le (by have := D.prepared.cover.1; positivity)
  change sqDist _ _≤(2*ρ)^2
  nlinarith only [hdist]

/-- The strong source-radius form. The scalar exclusion may enlarge 4ρ to
4U, while keeping the endpoint slack at the one fixed exact majorant U. -/
theorem endpoint_lens (hρ : ρ<radiusMajorant) (i j : Fin D.boundaryCount)
    (x : Fin D.prepared.m) (f g : D.prepared.toPreparedCover.Face)
    (hi : D.cycle.owner i∈f.val) (hxf : x∈f.val)
    (hj : D.cycle.owner j∈g.val) (hxg : x∈g.val) :
    length (vsub (arcMidpoint D i) (arcMidpoint D j))≤
      4*ρ+slack radiusMajorant (D.responsibility i)+
        slack radiusMajorant (D.responsibility j) := by
  have hs : ρ^2≤radiusMajorant^2 := pow_le_pow_left₀ D.prepared.cover.1 hρ.le 2
  exact common_lens _ _ _ _ radiusMajorant ρ _ _ (D.prepared.center x)
    ((cell_distance_le D.prepared.cover (D.cycle.arc_endpoints i).1).trans hs)
    ((cell_distance_le D.prepared.cover (D.cycle.arc_endpoints i).2).trans hs)
    ((cell_distance_le D.prepared.cover (D.cycle.arc_endpoints j).1).trans hs)
    ((cell_distance_le D.prepared.cover (D.cycle.arc_endpoints j).2).trans hs)
    (owner_near_inner D i x f hi hxf) (owner_near_inner D j x g hj hxg)

/-- Arbitrary real lifts, including a block crossing the chosen seam. The
four endpoint equalities must name the actual endpoint points; no ordering
or scalar estimate is hidden in this geometric producer. -/
theorem endpoint_lens_lifted (hρ : ρ<radiusMajorant)
    (i j : Fin D.boundaryCount) (x : Fin D.prepared.m)
    (f g : D.prepared.toPreparedCover.Face)
    (hi : D.cycle.owner i∈f.val) (hxf : x∈f.val)
    (hj : D.cycle.owner j∈g.val) (hxg : x∈g.val)
    (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀ : boundaryPoint a₀=boundaryPoint (D.cycle.turns i.castSucc))
    (ha₁ : boundaryPoint a₁=boundaryPoint (D.cycle.turns i.succ))
    (hb₀ : boundaryPoint b₀=boundaryPoint (D.cycle.turns j.castSucc))
    (hb₁ : boundaryPoint b₁=boundaryPoint (D.cycle.turns j.succ))
    (ha : a₁-a₀=D.responsibility i) (hb : b₁-b₀=D.responsibility j) :
    length (vsub (DiskCovering.Geometry.Basic.EndpointMidpoint.midpoint a₀ a₁) (DiskCovering.Geometry.Basic.EndpointMidpoint.midpoint b₀ b₁))≤
      4*radiusMajorant+slack radiusMajorant (a₁-a₀)+slack radiusMajorant (b₁-b₀) := by
  have h := endpoint_lens D hρ i j x f g hi hxf hj hxg
  have hmA : DiskCovering.Geometry.Basic.EndpointMidpoint.midpoint a₀ a₁=arcMidpoint D i := by simp only [DiskCovering.Geometry.Basic.EndpointMidpoint.midpoint,arcMidpoint,ha₀,ha₁]
  have hmB : DiskCovering.Geometry.Basic.EndpointMidpoint.midpoint b₀ b₁=arcMidpoint D j := by simp only [DiskCovering.Geometry.Basic.EndpointMidpoint.midpoint,arcMidpoint,hb₀,hb₁]
  rw [hmA,hmB,ha,hb]
  linarith

end
end DiskCovering.N14.Lower.Classification.Fan4Endpoints
