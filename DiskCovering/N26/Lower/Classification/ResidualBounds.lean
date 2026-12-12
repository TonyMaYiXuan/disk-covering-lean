module

public import DiskCovering.N26.Lower.B16.K9.Domain.Complete
public import DiskCovering.N26.Lower.B16.K9.Domain.Geometry
public import DiskCovering.N26.Lower.B16.K9.Winding.Original
public import DiskCovering.N26.Lower.B16.K9.Radial.FourOriginal
public import DiskCovering.N26.Lower.B16.K9.Stars.Original
public import DiskCovering.N26.Lower.B16.K9.Radial.SharedOriginal
public import DiskCovering.N26.Lower.Classification.ShellLower
public import DiskCovering.N26.Lower.Classification.SeventeenCuts
public import DiskCovering.N26.Lower.Classification.CompetitorAngles
public import DiskCovering.N26.Lower.Minimality.BoundaryCaps
public import DiskCovering.N26.Lower.Minimality.Fourteen
public import DiskCovering.N26.Lower.Minimality.WordDomain
public import DiskCovering.N26.Lower.Minimality.InwardCatalog
public import DiskCovering.N26.Lower.Minimality.FanSheets.Catalog
public import DiskCovering.N26.Lower.Minimality.SignedFan
public import DiskCovering.N26.Lower.Minimality.NineAttached
public import DiskCovering.N26.Lower.B15.Core.ShellDegree
public import DiskCovering.N26.Lower.B15.Core.CappedStar
public import DiskCovering.N26.Lower.B16.K9.FullWindows
public import DiskCovering.N26.Lower.B16.K9.Closure
public import DiskCovering.N26.Lower.B16.FanPrices.Original
public import DiskCovering.N26.Lower.B16.TrialWindows.Original
public import DiskCovering.N26.Lower.B16.K9.Prices.Catalog
public import DiskCovering.N26.Lower.B16.K9.Greedy.Catalog
public import DiskCovering.N26.Lower.B15.Physical.Catalog
public import DiskCovering.N26.Lower.B15.Priced.Original
public import DiskCovering.N26.Lower.B15.RimLast.OriginalPrices
public import DiskCovering.N26.Lower.Residual.MaxDegree
public import DiskCovering.N26.Lower.B16.Uniform.Saturated
public import DiskCovering.N26.Lower.B16.K9.RepeatedTurns
public import DiskCovering.N26.Lower.B16.Ring.Ordinary
public import DiskCovering.N26.Lower.B16.Ring.SharedChord
public import DiskCovering.N26.Lower.B16.Ring.AttachmentExclusion
public import DiskCovering.N26.Lower.B16.Spatial.Catalog
public import DiskCovering.N26.Lower.B16.CoreSpatial.Catalog
public import DiskCovering.N26.Lower.B16.CapFree.Catalog
public import DiskCovering.N26.Lower.B16.CoreArea.Catalog
public import DiskCovering.N26.Lower.B16.DoubleArea.Catalog
public import DiskCovering.N26.Lower.B16.CapWords.Catalog
public import DiskCovering.N26.Lower.B16.K9.Signed.Catalog
public import DiskCovering.N26.Lower.B16.K9.WindowTrials.Terminals
public import DiskCovering.N26.Lower.B16.CorePaths.Catalog
public import DiskCovering.N26.Lower.B15.K9.Core.Closure
public import DiskCovering.N26.Lower.B15.K10.Lookup.Original
public import DiskCovering.N26.Lower.B15.RimLast.MarkedPrices
public import DiskCovering.N26.Lower.Minimality.OriginalAreaLedger

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper)
open Root (radius_le_workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Minimality DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock Minimality.BoundaryCaps26
open scoped Classical BigOperators
noncomputable section

/-- Independent exclusion for every real fifteen-owner cover at the working cap. -/
theorem fifteen_excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (hm : D.m=26) (hb : D.B=15) : False := by
    obtain ⟨C⟩ := original_cycle D cap
    obtain ⟨lo,hi⟩ := (shell_cases C hm).2.1 hb
    obtain ⟨A⟩ := ActualCentral.frame_of_competitor D cap
    have sized := Minimality.RimCounts.exhaustive D A cap hm hb C
    have eight : A.rim.size≠8 := fun h => Minimality.EightSteps.excludes D A cap hm hb h
    have sz := sized.1
    have full : originalBlock A.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
      rcases (show A.rim.size=9 ∨ A.rim.size=10 by omega) with nine|ten
      · exact Minimality.NineAttached.full D A hm hb cap nine
      · exact (Minimality.OriginalAreaLedger.ten_core_card D A hm hb ten).1
    have ten : A.rim.size=10 := by
      by_contra h
      exact B15.K9.Core.Residual.B15NineCore.excludes D A hm hb cap (by omega) full
    exact B15.K10.Lookup.Residual.B15TenLookup.excludes D A hm hb cap ten full

/-- The eight- and nine-shell alternatives are both for the given covering. -/
theorem sixteen_excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (hm : D.m=26) (hb : D.B=16) (noncandidate : ¬Nonempty (CandidateMap D)) : False := by
  obtain ⟨A⟩ := ActualCentral.frame_of_competitor D cap
  obtain ⟨full,ten,regime⟩ := B16.Ring.Residual.B16Ring.full_regimes D A cap hm hb
  rcases regime with ⟨eight,_⟩ | ⟨nine,single⟩
  · exact noncandidate (B16.CapWords.Residual.B16CapWords.eight_forces D A hm hb eight ten full cap)
  · exact B16.K9.Domain.Residual.B16NineDomain.excludes D A hm hb nine cap ten full single

theorem shellBounds : ShellBounds radius radius_le_workingUpper where
  fourteen D _ hm hb _ _ := Minimality.Fourteen.excludes D radius_le_workingUpper hm hb
  fifteen D _ hm hb _ _ := fifteen_excludes D radius_le_workingUpper hm hb
  sixteen D _ hm hb _ _ nc := sixteen_excludes D radius_le_workingUpper hm hb nc
  seventeen D _ _ hm hb _ _ _ _ _ := seventeen_impossible D radius_le_workingUpper hm hb
  candidate := fun _ T => T.lower radius_le_workingUpper

end
end DiskCovering.N26.Lower.Classification
