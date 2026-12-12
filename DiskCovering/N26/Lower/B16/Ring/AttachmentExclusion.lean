module

public import DiskCovering.N26.Lower.B16.Ring.AttachmentLedger
public import DiskCovering.N26.Lower.B16.Ring.AttachmentCostCatalog

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (endpoints)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

/-- The original eight-shell block with one exterior attachment is impossible.
The location, price row, endpoints and all site radii refer to this cover. -/
theorem attachment_excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (cap : R≤workingUpper)
    (hm : D.m=26) (hb : D.B=16) (eight : A.rim.size=8)
    {u : Fin D.m} (extra : interiorSites D.center\originalBlock A.root={u})
    (single : deepSites D.center={A.root.val}) : False := by
  obtain ⟨C⟩ := original_cycle D cap
  obtain ⟨row,member,hit,p,read,weighted,endpoints⟩ :=
    AttachmentDomain.actual_budget D A cap C hb hm eight extra single
  obtain ⟨costs⟩ := AttachmentCosts.actual_prices member read hit
  apply AttachmentCosts.original_costs_exclude D A cap C hm hb eight p _ single weighted endpoints
  simpa only [DiskCovering.N26.Lower.Residual.Star.scaled_length] using costs

/-- All ten original interior sites belong to the root block in either
remaining sixteen-owner geometry. -/
theorem full_regimes {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=16) :
    originalBlock A.root=interiorSites D.center ∧ (originalBlock A.root).card=10 ∧
    ((A.rim.size=8 ∧ (deepSites D.center).card=2) ∨
      (A.rim.size=9 ∧ deepSites D.center={A.root.val})) := by
  rcases actual_regimes D A hb cap hm with ⟨eight,_,one,u,extra⟩|⟨eight,full,ten,two⟩|⟨nine,full,ten,one⟩
  · exact (attachment_excludes D A cap hm hb eight extra one).elim
  · exact ⟨full,ten,Or.inl ⟨eight,two⟩⟩
  · exact ⟨full,ten,Or.inr ⟨nine,one⟩⟩

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
