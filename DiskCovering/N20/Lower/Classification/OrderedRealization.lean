module

public import DiskCovering.N20.Lower.Classification.AngularGeometry

@[expose] public section

/-! A physical network with its genuinely ordered responsibility angles.
This is continuous geometric data. In particular it contains no accepted
forest domain or force inequality; those are derived from these angles and
the same realization by AngularDomain. -/

namespace DiskCovering.N20.Lower.Classification

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.LiteralTransport DiskCovering.N20.Lower.Classification.AngularGeometry Residual.Forest

structure OrderedRealization {n F : ℕ} (G : Network 20 (n+1) F) (r : ℝ) where
  realization : Realization G r
  angles : Fin n → ℝ
  ordered : OrderedAngles angles
  anchors : ∀ i,realization.anchor i=boundaryPoint (fullAngle angles i)

namespace OrderedRealization

variable {n F : ℕ} {G : Network 20 (n+1) F} {r : ℝ} (x : OrderedRealization G r)

theorem anchor_zero : x.realization.anchor 0=(1,0) := by
  simpa [fullAngle,boundaryPoint] using x.anchors 0

theorem anchor_succ (i : Fin n) :
    x.realization.anchor i.succ=boundaryPoint (x.angles i) := by
  simpa [fullAngle] using x.anchors i.succ

end OrderedRealization
end DiskCovering.N20.Lower.Classification
