module

public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.OneDeepPatch
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.LocalPort

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}

/-- Every ordinary eleven-shell, one-deep low-degree patch is excluded. The
canonical reading and all triangle incidences are supplied by the input
Voronoi diagram. -/
theorem excludes_eleven (A : Frame d σ C) (h16 : C.count=16) (h11 : A.rim.size=11)
    (ho : IsEmpty (OwnerFace d)) (hw : ∀ i,A.advance i≤3)
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (hp : PrivateWitnesses d σ)
    {x : Fin 28} (hx : x∉unitBoundaryCells d) (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5) : False := by
  obtain ⟨Q,z,D,_⟩:=DiskCovering.N28.Lower.B16.LowDegree.RimBudget.eleven_le A h16 hu.le h11
  obtain ⟨rev,S,word,_⟩:=DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.original A h16 h11 (by decide) Q ho hw hn hu hp hx hd
  obtain ⟨s,hm,eq⟩:=ElevenBlocks.at_word word
  obtain ⟨l,inBank,inList⟩:=List.mem_flatten.mp hm
  exact Router.excludes s (List.all_eq_true.mp (ElevenBlocks.accepted inBank) s inList) S D eq
    h16 h11 Q ho hn hu hp hx hd

end
end DiskCovering.N28.Lower.B16.LowDegree.WideCore
