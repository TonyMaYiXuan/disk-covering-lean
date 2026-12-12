module

public import DiskCovering.N30.Lower.B18.Caps.Read
public import DiskCovering.N30.Lower.B18.Caps.Fields.Rules

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapOriginal

open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels K10.B18Actual.TenOuter DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree

structure Catalog (kind : Bool) where
  atMother : Fin (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.models kind).size→Fields.B18Actual.CapField.Certified
  center j : (atMother j).pattern.center=(DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.models kind)[j]
  wide j : (atMother j).pattern.wide=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.wideTag kind (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.models kind)[j]

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)
local notation "W" => originalWord M P hk whole
local notation "C" => DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y
local notation "A" => Planar.B18Actual.ActiveCycle.labels M P hk x y
local notation "X" => Planar.Deep.B18Actual.DeepArcs.near M P hk x

include hb in
/-- The original central fans select the mother and its orientation. The
single original ear selects the receiver and its offset. Reindexing these
same two pieces gives all forty faces used by the chosen price. -/
theorem apply_original (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (one : ears D=1) (kind : Bool) (prices : Catalog kind)
    (dx : (neighbors M.diagram.center x).card=5) (dy : (neighbors M.diagram.center y).card=(if kind then 6 else 7))
    (s : Fin 10) (four : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.marked C s) (placement : kind=true ∨ DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.shortHat A X)
    (accept : ∀(rev : Bool) (t : Fin 10) (h : Fin (((originalWord M P hk whole).width) t)),DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.marked W t h.val →
      DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.reading W s rev t h.val∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.words (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.wideFan kind A X)) : False := by
  obtain ⟨j,r,core,tag⟩:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.physical M P hk whole hb x y hm pair edge kind dx dy s four placement
  obtain ⟨t,h,cut⟩:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.original M P hk whole one
  let w:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.reading W s r t h.val
  let cert:=prices.atMother j
  let c:=(DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.models kind)[j]
  have center : cert.pattern.center=c:=prices.center _
  have wide : cert.pattern.wide=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.wideFan kind A X:=(prices.wide _).trans tag
  have bound : w∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.words cert.pattern.wide:=wide.symm ▸ accept r t h cut
  have input : w∈Fields.B18Actual.CapField.inputs cert.pattern:=by
    cases b : cert.pattern.wide <;> simpa [Fields.B18Actual.CapField.inputs,DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.narrow,DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.broad,b] using bound
  have place:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.mount c (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.mothers_centered kind j) cert.pattern.wide w bound s r
  have same : K10.B18Actual.TenFaceMap.source M P hk whole x y=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.rendered c s r ∪
      DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.annulus (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.realWord s r w):=by
    unfold K10.B18Actual.TenFaceMap.source K10.B18Actual.TenOuter.raw DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.annulus
    change (C ∪ _) ∪ _=_
    rw [core,DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.realizes W s r t h cut,Finset.union_assoc]
  apply Fields.B18Actual.CapField.at_frame M P hk whole hb x y hm pair edge cert.pool cert.pattern cert.complete w input
    (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.gauge s r w) r
  rw [center,same]
  exact place

include hb in
theorem receivers (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (one : ears D=1) (kind : Bool) (prices : Catalog kind)
    (dx : (neighbors M.diagram.center x).card=5) (dy : (neighbors M.diagram.center y).card=(if kind then 6 else 7))
    (s : Fin 10) (four : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.marked C s) (placement : kind=true ∨ DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.shortHat A X)
    (zero : steps W s=0) (digits : ∀i : Fin 10,i≠s → steps W i=1 ∨ steps W i=2 ∨ steps W i=3)
    (positions : ∀(rev : Bool) (t : Fin 10) (h : Fin (((originalWord M P hk whole).width) t)),DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.marked W t h.val →
      let w:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.reading W s rev t h.val
      let wide:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.wideFan kind A X
      w.steps.count 3≤(if wide then 3 else 2) ∧ DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.near wide w=true) : False := by
  apply apply_original M P hk whole hb x y hm pair edge one kind prices dx dy s four placement
  intro rev t h mark
  obtain ⟨count,close⟩:=positions rev t h mark
  exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.admitted W s rev t h mark _ zero digits (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.original_sum M P hk whole hb one) count close

include hb in
theorem balanced (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (one : ears D=1) (kind : Bool) (prices : Catalog kind)
    (dx : (neighbors M.diagram.center x).card=5) (dy : (neighbors M.diagram.center y).card=(if kind then 6 else 7))
    (s : Fin 10) (four : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.marked C s) (placement : kind=true ∨ DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.shortHat A X)
    (measure : ∀i : Fin 10,steps W i=(if i=s then 0 else 2)) : False := by
  apply apply_original M P hk whole hb x y hm pair edge one kind prices dx dy s four placement
  intro rev t h mark
  apply DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.regular_input W s rev t h
  intro i
  exact (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.true_steps W t h mark i).symm.trans (measure i)

end
end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapOriginal
