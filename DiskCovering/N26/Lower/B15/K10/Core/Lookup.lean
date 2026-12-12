module

public import DiskCovering.N26.Lower.B15.K9.Core.Model
public import DiskCovering.N26.Lower.B15.K10.Core.DeepDegree
public import DiskCovering.N26.Lower.B15.K10.Core.Blocks.Block000
public import DiskCovering.N26.Lower.B15.K10.Core.Blocks.Block001
public import DiskCovering.N26.Lower.B15.K10.Core.ProjectionCatalog

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Lookup
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality K9.Dispatch.Residual.B15NineDispatch DiskCovering.N26.Lower.Residual.FanTopology Exact.Certificate.CompactStream
open K9.Core.Residual.B15NineCore (Locator CheckedQuery readLocator checkChoices found paid_in removedAt survivesAt)

def turnShapes : List Faces := (DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.TurnPrices.rows Blocks.Residual.B15TenCore.TurnPrices.data).map fun r => r.price.faces
def previous : List Faces := DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.physicalFaces ++ Blocks.Residual.B15TenCore.WordPrices.shapes ++ turnShapes

def pool := previous ++ DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Projection.faces

theorem prior_absent {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Classification.ActualCentral.Frame D.center D.rho D.boundary)
    (hb : D.B=15) (full : DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock A.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center)
    (hm : D.m=26) (ten : A.rim.size=10) (cap : R≤workingUpper) (pl : Minimality.PhysicalChart.Placement)
    (flip : Bool) (q : Faces) (mem : q∈previous)
    (fit : Minimality.SignedFan.fits (Minimality.SignedFan.realFan D A hb full) (Minimality.SignedFan.realMask D A hb) pl flip q=true) : False := by
  rcases List.mem_append.mp mem with first|last
  · rcases List.mem_append.mp first with old|word
    · exact Minimality.SignedFan.excludes D A hb full hm (by omega) cap pl flip q old fit
    · exact Blocks.Residual.B15TenCore.WordPrices.absent D A hb full hm (by omega) cap pl flip word fit
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp last
    exact RimLast.Residual.B15RimLast.excludes_chart r.price (DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.TurnPrices.sound Blocks.Residual.B15TenCore.TurnPrices.data_checked hr)
      (Minimality.SignedFan.chart D A hb full hm (by omega) cap pl flip r.price.faces fit) hm hb cap

/-- Original codes are sorted once. This order is independent of the coordinate
choice of every exterior fan. The angular and degree screens keep the original labels. -/
def source (ear : Bool) := ((DiskCovering.N26.Lower.B15.Core.Residual.B15Core.codes 10).mergeSort.filter (degreeOK ear)).map fun n =>
  (n,Minimality.CoreOrientation.positive 10 (Minimality.SignedFan.decode n))

structure Sheet where
  fan : Fan
  bad : Nat
  locators : List Locator
  choices : List Nat

def originals (s : Sheet) := (source (Domain.Residual.B15TenDomain.hasEar s.fan)).filter fun cn =>
  cn.1 &&& s.bad == 0

def Sheet.whole (pool : List Faces) (s : Sheet) := s.locators.any fun l => (l.queryIn pool s.fan).paid []

def Sheet.check (pool : List Faces) (s : Sheet) : Bool :=
  Sheet.whole pool s || (decide (s.fan.length=10 ∧ s.bad=removedAt 10 s.fan) &&
    checkChoices ((s.locators.map fun p => p.queryIn pool s.fan).toArray) (originals s) s.choices)

theorem Sheet.sound (pool : List Faces) {s : Sheet} (ok : Sheet.check pool s=true)
    (n : Nat) (o : Macro.Residual.B15Macro.Pin) (valid : n∈DiskCovering.N26.Lower.B15.Core.Residual.B15Core.codes 10)
    (deg : degreeOK (Domain.Residual.B15TenDomain.hasEar s.fan) n=true)
    (w : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.admissible 10 (fixedRows 10 s.fan o) n=true)
    (c : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.noSharedChord 10 (fixedRows 10 s.fan o) n=true) :
    ∃ pl flip q, q∈pool ∧ Minimality.SignedFan.fits s.fan n pl flip q=true := by
  rcases Bool.or_eq_true_iff.mp ok with whole|ok
  · obtain ⟨l,_,yes⟩ := List.any_eq_true.mp whole
    let h := l.queryIn pool s.fan
    obtain ⟨valid,empty⟩ := Bool.and_eq_true_iff.mp yes
    have none : h.inner=[] := by
      cases e : h.inner with
      | nil => rfl
      | cons t ts =>
        have false_ := List.all_eq_true.mp empty t (show t∈h.inner by simp [e])
        simp [Minimality.PhysicalFans.covered] at false_
    have yes' : h.paid (Minimality.CoreOrientation.positive s.fan.length (Minimality.SignedFan.decode n))=true := by
      unfold K9.Core.Residual.B15NineCore.CheckedQuery.paid
      rw [none]
      simpa using valid
    obtain ⟨q,hq,hit⟩ := paid_in pool (loc:=l) yes'
    exact ⟨l.p,l.flip,q,hq,hit⟩
  obtain ⟨attrs,paid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sz,bad⟩ := of_decide_eq_true attrs
  let cn := (n,Minimality.CoreOrientation.positive 10 (Minimality.SignedFan.decode n))
  have cu : n∈(DiskCovering.N26.Lower.B15.Core.Residual.B15Core.codes 10).mergeSort := (List.mergeSort_perm _ _).mem_iff.mpr valid
  have avail : cn∈source (Domain.Residual.B15TenDomain.hasEar s.fan) := List.mem_map.mpr
    ⟨n,List.mem_filter.mpr ⟨cu,deg⟩,rfl⟩
  have col : cn∈originals s := List.mem_filter.mpr ⟨avail,by
    simp [cn,bad,survivesAt 10 n o w c]⟩
  obtain ⟨r,hr,yes⟩ := found paid col
  obtain ⟨loc,_,eq⟩ := List.mem_map.mp (List.mem_toArray.mp hr)
  rw [←eq] at yes
  obtain ⟨q,hq,matchQ⟩ := paid_in pool (n:=n) (loc:=loc) (fan:=s.fan)
    (by simpa only [sz] using yes)
  exact ⟨loc.p,loc.flip,q,hq,matchQ⟩

end DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Lookup
