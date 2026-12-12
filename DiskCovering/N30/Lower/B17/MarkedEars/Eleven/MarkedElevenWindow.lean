module

public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeWindow
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenWindow
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open Rings.RingMesh Caps.MarkedCapMarket DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section

/-- The original placement supplies the central cells, the oriented single-ear
collar and its common phase test on the same seventeen physical switches. -/
theorem physical {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk:P.size=11) (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
    (S:Classification.OriginalShape.Shape M P) (one:ears M.diagram=1)
    (low:∃v∈Q M.diagram,(neighbors M.diagram.center v).card≤5) :
    ∃(two : (deepSites M.diagram.center).card=2) (a : Fin P.size) (p : Whole.Eleven.ElevenCatalog.Placement)
      (_ : p.model.val<664) (q : Motion 11) (w : Code 11),
      let C:=Whole.Eleven.ElevenCatalog.rebase P a
      Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M C hk two) p ∧ Synchronized M C hk q whole w ∧
      w.ear=some (0,0) ∧ spelling w∈Three.MarkedThreeWindow.remaining 11 ∧
      ∀swap : Bool,DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.paid w
        (DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.triples (DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.central (Whole.Eleven.ElevenGraph.raw M C hk two) q swap))=false:=by
  obtain ⟨two,a,p,v,lim,placed,sync,_,j,high⟩:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedBalancedSource.eleven M P hm hb whole hk S one low
  let C:=Whole.Eleven.ElevenCatalog.rebase P a
  have actual:∃i,B18.Planar.B18Actual.RunGeometry.steps M C whole i=3:=⟨_,(sync.steps j).symm.trans high⟩
  obtain ⟨q,w,H,flag,keep⟩:=Three.MarkedThreeWindow.physical M C hk hm hb whole (Or.inr rfl) one actual
  have mesh:=Rings.RingMesh.mesh M C hk hb q whole H one.le
  refine ⟨two,a,p,lim,q,w,placed,H,flag,keep,?_⟩
  intro swap
  cases found:DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.paid w (DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.triples (DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.central (Whole.Eleven.ElevenGraph.raw M C hk two) q swap)) with
  | false=>rfl
  | true=>exact (DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.excluded M C hk two hm hb whole q swap w mesh one found).elim

end
end DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenWindow
