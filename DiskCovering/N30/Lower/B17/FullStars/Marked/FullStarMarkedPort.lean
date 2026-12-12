module

public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRun
public import DiskCovering.N30.Lower.B17.FullStars.FullStarPortGeometry

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPort
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry B18.K9.Shell.Ears.NinePath B18.K9.Shell.Ears.NinePath.Ring B18.K9.Shell.Ears.TwoEars.Fan B18.TwoEars.Fan
open DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (hb:M.diagram.B=17) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (p:Placement) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "bill₀" => bill M P hk two p

include hb in
/-- The edge, two owner rays, shell angle and interface legs all come from this one
physical shell occurrence; the cut type records its actual jump of two owner steps. -/
theorem paid (hm:M.diagram.m=30) (one:ears D=1) (w:Code) (H:Synchronized M P hk p whole w) (z:Whole.Eleven.ElevenNumbering.Outer w)
    (mode:Kind) (l r:Bool) (cost:ℚ)
    (cutType:isCut mode=decide (let q:=Whole.Eleven.ElevenWord.outerPort M P hk p whole H z.1 z.2
      jump M P whole q.1 q.2=2))
    (yes:check (if !l && r then DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedFace.mirrorMode mode else mode) (DiskCovering.N30.Lower.B17.FullStars.FullStarPort.keyOf p.model w z)
      (l || r) (l && r) cost=true):
    let q:=Whole.Eleven.ElevenWord.outerPort M P hk p whole H z.1 z.2
    let f:=atom M P whole q.1 q.2
    let a:=left M P whole q.1 q.2
    let b:=right M P whole q.1 q.2
    let s:=P.vertex q.1
    (marked.turn/100000:ℝ)*B18.K9.Shell.Ears.NinePath.Ring.turn D a b-B18.K9.Shell.Ears.NinePath.Retained.wedge D a b-
      DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedFace.alpha l*eta D a b-DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedFace.alpha r*eta D b a+
        bill₀ marked w f+DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedFace.extra M s (O D a) (O D b) f l r+
        tip mode (outerRadius D a) (outerRadius D b)≤(cost:ℝ):=by
  let q:=Whole.Eleven.ElevenWord.outerPort M P hk p whole H z.1 z.2
  let i:=DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId z.1
  let s:=P.vertex q.1
  let a:=left M P whole q.1 q.2
  let b:=right M P whole q.1 q.2
  let f:=atom M P whole q.1 q.2
  have actual:=atom_incidence M P whole q.1 q.2
  have edge:=ports M P whole (mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)) q.1 q.2
  rw [←cutType] at edge
  obtain ⟨_,_,xa,xb,ab,_⟩:=directed_edge_owners M.diagram.normalizedCover f actual.2.2
  have hit:=DiskCovering.N30.Lower.B17.FullStars.FullStarPort.shell_hit M P hk hb p whole H one.le two z
  have shell:coord M P hk two p (lift i)=s:=DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shell M P hk two p z.1
  have pay:=DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedFace.original M P hk two p w i f actual.2.1 hit a b xa xb ab l r mode cost edge yes
  rw [shell] at pay
  exact pay

end
end DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPort
