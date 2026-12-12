module

public import DiskCovering.N28.Lower.B16.FlatAlternative.Original
public import DiskCovering.N28.Lower.Classification.ActualCompetitor

@[expose] public section

namespace DiskCovering.N28.Lower.B16.FlatAlternative
open Geometry.UnitDiskVoronoi (PrivateWitnesses)

open Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N28.Lower.B16.CentralRuns
open DiskCovering.N28.Lower.Classification DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral

variable {d : Fin 28 → Point}

/-- On the actual sixteen-owner cover, every within-run excess is ruled out
by the same exact scalar response on the full ordered angular domain. -/
theorem excludes_inner_excess {σ : ℝ} (A : ActualCompetitor d σ) (hp : PrivateWitnesses d σ)
    (h16 : A.diagram.cycle.count=16)
    {F : Frame d σ A.diagram.cycle} (R : Run F) (H : K9.DeepCount.Shape F)
    (hQ : originalBlock F.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (h9 : F.rim.size=9) (h3 : (deepSites d).card=3)
    (e : Fin 9) (he : e.val%3≠0)
    (word : ∀ i,F.advance (R.read i)=CentralRuns.Run.minimal i+(if i=e then 1 else 0)) : False := by
  obtain ⟨G⟩ := recognized R H h16 hQ h9 h3 ho e he word
  exact exclude_placement G A.normalized hp A.diagram.normalized

end DiskCovering.N28.Lower.B16.FlatAlternative
