module

public import DiskCovering.N26.Lower.B15.K10.Lookup.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Lookup.Residual.B15TenLookup
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (index)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open K9.Dispatch.Residual.B15NineDispatch Core.Residual.B15TenCore.Lookup

/-- All 370 exterior fans, both actual directions and all ten choices of the
first sector, use the central triangle code of the very same covering. -/
theorem excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Classification.ActualCentral.Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) (ten : A.rim.size=10)
    (full : originalBlock A.root=interiorSites D.center) :
    False := by
  obtain ⟨f,r,j,hf,id⟩ := Domain.Residual.B15TenDomain.based D A hm hb cap ten full
  obtain ⟨k,hk,stored⟩ := List.getElem_of_mem hf
  obtain ⟨p,hp,where_⟩ := List.any_eq_true.mp (List.all_eq_true.mp complete k (List.mem_range.mpr hk))
  cases read : readGroup p.val with
  | none => simp [read] at where_
  | some g =>
    have k_eq : g.index=k := by simpa only [read,Option.any_some,beq_iff_eq] using where_
    have canonical : g.fan=f := by simp [Group.fan,k_eq,List.getD,hk,stored]
    obtain ⟨valid,named⟩ := p.property g read
    obtain ⟨i,hi,ok⟩ := g.oriented_row valid named r j
    rw [canonical,←id] at hi
    have cut := K9.Dispatch.Residual.B15NineDispatch.fixed_checks D A hb full hm cap
    have ds := Core.Residual.B15TenCore.actual_degree D A hb full hm ten cap
    have code := DiskCovering.N26.Lower.B15.Core.Residual.B15Core.actual_code D A hb hm full (Or.inr ten)
    dsimp only at cut
    rw [ten,←hi] at cut
    rw [ten] at code
    rw [←hi] at ds
    obtain ⟨pl,flip,q,mem,fit⟩ := Core.Residual.B15TenCore.Lookup.Sheet.sound pool ok _ (startPin D A hb) code ds cut.1 cut.2.1
    rw [hi] at fit
    rcases List.mem_append.mp mem with earlier|projected
    · exact prior_absent D A hb full hm ten cap pl flip q earlier fit
    · exact Core.Residual.B15TenCore.Projection.absent D A hb full hm (by omega) cap pl flip q projected fit

end DiskCovering.N26.Lower.B15.K10.Lookup.Residual.B15TenLookup
