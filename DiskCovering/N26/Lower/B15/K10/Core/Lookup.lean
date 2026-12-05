module

public import DiskCovering.N26.Lower.B15.K9.Core.Model
public import DiskCovering.N26.Lower.B15.K10.Core.DeepDegree
public import DiskCovering.N26.Lower.B15.K10.Core.Blocks.Block000
public import DiskCovering.N26.Lower.B15.K10.Core.Blocks.Block001
public import DiskCovering.N26.Lower.B15.K10.Core.ProjectionCatalog

@[expose] public section

namespace DiskCovering.N26.Residual.B15TenCore.Lookup
open UnitDiskVoronoi Classification Minimality B15NineDispatch FanTopology CompactData
open B15NineCore (Locator CheckedQuery readLocator checkChoices found paid_in removedAt survivesAt)

def turnShapes : List Faces := (TurnPrices.rows TurnPrices.data).map fun r => r.price.faces
def previous : List Faces := B15Physical.physicalFaces ++ WordPrices.shapes ++ turnShapes

def pool := previous ++ Projection.faces

theorem prior_absent {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : ActualCentral.Frame D.center D.rho D.boundary)
    (hb : D.B=15) (full : CentralRootBlock.originalBlock A.root=TwoLayerBoundaryCount.interiorSites D.center)
    (hm : D.m=26) (ten : A.rim.size=10) (cap : R≤workingUpper) (pl : PhysicalChart.Placement)
    (flip : Bool) (q : Faces) (mem : q∈previous)
    (fit : SignedFan.fits (SignedFan.realFan D A hb full) (SignedFan.realMask D A hb) pl flip q=true) : False := by
  rcases List.mem_append.mp mem with first|last
  · rcases List.mem_append.mp first with old|word
    · exact SignedFan.excludes D A hb full hm (by omega) cap pl flip q old fit
    · exact WordPrices.absent D A hb full hm (by omega) cap pl flip word fit
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp last
    exact B15RimLast.excludes_chart r.price (TurnPrices.sound TurnPrices.data_checked hr)
      (SignedFan.chart D A hb full hm (by omega) cap pl flip r.price.faces fit) hm hb cap

/-- Original codes are sorted once. This order is independent of the coordinate
choice of every exterior fan. The angular and degree screens keep the original labels. -/
def source (ear : Bool) := ((B15Core.codes 10).mergeSort.filter (degreeOK ear)).map fun n =>
  (n,CoreOrientation.positive 10 (SignedFan.decode n))

structure Sheet where
  fan : Fan
  bad : Nat
  locators : List Locator
  choices : List Nat

def originals (s : Sheet) := (source (B15TenDomain.hasEar s.fan)).filter fun cn =>
  cn.1 &&& s.bad == 0

def Sheet.whole (pool : List Faces) (s : Sheet) := s.locators.any fun l => (l.queryIn pool s.fan).paid []

def Sheet.check (pool : List Faces) (s : Sheet) : Bool :=
  Sheet.whole pool s || (decide (s.fan.length=10 ∧ s.bad=removedAt 10 s.fan) &&
    checkChoices ((s.locators.map fun p => p.queryIn pool s.fan).toArray) (originals s) s.choices)

theorem Sheet.sound (pool : List Faces) {s : Sheet} (ok : Sheet.check pool s=true)
    (n : Nat) (o : B15Macro.Pin) (valid : n∈B15Core.codes 10)
    (deg : degreeOK (B15TenDomain.hasEar s.fan) n=true)
    (w : B15Core.admissible 10 (fixedRows 10 s.fan o) n=true)
    (c : B15Core.noSharedChord 10 (fixedRows 10 s.fan o) n=true) :
    ∃ pl flip q, q∈pool ∧ SignedFan.fits s.fan n pl flip q=true := by
  rcases Bool.or_eq_true_iff.mp ok with whole|ok
  · obtain ⟨l,_,yes⟩ := List.any_eq_true.mp whole
    let h := l.queryIn pool s.fan
    obtain ⟨valid,empty⟩ := Bool.and_eq_true_iff.mp yes
    have none : h.inner=[] := by
      cases e : h.inner with
      | nil => rfl
      | cons t ts =>
        have false_ := List.all_eq_true.mp empty t (show t∈h.inner by simp [e])
        simp [PhysicalFans.covered] at false_
    have yes' : h.paid (CoreOrientation.positive s.fan.length (SignedFan.decode n))=true := by
      unfold CheckedQuery.paid
      rw [none]
      simpa using valid
    obtain ⟨q,hq,hit⟩ := paid_in pool (loc:=l) yes'
    exact ⟨l.p,l.flip,q,hq,hit⟩
  obtain ⟨attrs,paid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sz,bad⟩ := of_decide_eq_true attrs
  let cn := (n,CoreOrientation.positive 10 (SignedFan.decode n))
  have cu : n∈(B15Core.codes 10).mergeSort := (List.mergeSort_perm _ _).mem_iff.mpr valid
  have avail : cn∈source (B15TenDomain.hasEar s.fan) := List.mem_map.mpr
    ⟨n,List.mem_filter.mpr ⟨cu,deg⟩,rfl⟩
  have col : cn∈originals s := List.mem_filter.mpr ⟨avail,by
    simp [cn,bad,survivesAt 10 n o w c]⟩
  obtain ⟨r,hr,yes⟩ := found paid col
  obtain ⟨loc,_,eq⟩ := List.mem_map.mp (List.mem_toArray.mp hr)
  rw [←eq] at yes
  obtain ⟨q,hq,matchQ⟩ := paid_in pool (n:=n) (loc:=loc) (fan:=s.fan)
    (by simpa only [sz] using yes)
  exact ⟨loc.p,loc.flip,q,hq,matchQ⟩

end DiskCovering.N26.Residual.B15TenCore.Lookup
