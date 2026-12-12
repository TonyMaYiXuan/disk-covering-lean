module

public import DiskCovering.N28.Lower.B16.CentralCandidate
public import DiskCovering.N28.Lower.B16.FlatAlternative.Physical
public import DiskCovering.N28.Lower.Classification.ActualCompetitor
public import DiskCovering.N28.Lower.Classification.CandidateLower

@[expose] public section

namespace DiskCovering.N28.Lower.B16.CentralCandidate
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open DiskCovering.N28.Lower.Classification DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral DiskCovering.N28.Lower.Classification.CaseCover
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock DiskCovering.N28.Lower.B16.CentralRuns Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi

/-- The seam case of the original sixteen-owner diagram gives both the
lower bound at its covering radius and the margin for radial transport. -/
theorem actual_bounds {d : Fin 28 → Point} {σ : ℝ} (A : ActualCompetitor d σ)
    (hp : PrivateWitnesses d σ) (h16 : A.diagram.cycle.count=16)
    {F : Frame d σ A.diagram.cycle} (R : Run F)
    (hQ : originalBlock F.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hd : ∀ z∉unitBoundaryCells d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)
    (e : Fin 9) (he : e.val%3=0)
    (hadv : ∀ i, F.advance (R.read i)=CentralRuns.Run.minimal i+(if i=e then 1 else 0)) :
    radius ≤ σ ∧ ∀ i, length (d i)<24/25 := by
  obtain ⟨E⟩ := of_seam R h16 hQ ho A.diagram.normalized hd e he hadv
  obtain ⟨G⟩ := DiskCovering.N28.Lower.Classification.CandidateGraph.originals_of_contacts E A.normalized hp
  exact G.competitor_bounds A.diagram.normalized A.covering A.strict

/-- With nine shell sites and zero owner ears, an extra slot at a seam
gives the candidate bounds and an extra slot inside a run is impossible. -/
theorem no_ear_nine_bounds {d : Fin 28 → Point} {σ : ℝ} (A : ActualCompetitor d σ)
    (hp : PrivateWitnesses d σ) (h16 : A.diagram.cycle.count=16)
    {F : Frame d σ A.diagram.cycle} (hQ : originalBlock F.root=interiorSites d)
    (h9 : F.rim.size=9) (h3 : (deepSites d).card=3) (ho : IsEmpty (OwnerFace d))
    (hd : ∀ z∉unitBoundaryCells d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card) :
    radius ≤ σ ∧ ∀ i, length (d i)<24/25 := by
  have H := K9.DeepCount.shape_of_degree F hp hd
  obtain ⟨R⟩ := exists_run F H h9 h3
  rcases R.alternatives H h16 hQ hd h9 h3 with ⟨hc,_⟩ | ⟨_,e,w⟩
  · have hz := Fintype.card_eq_zero_iff.mpr ho
    omega
  · by_cases h : e.val%3=0
    · exact actual_bounds A hp h16 R hQ ho hd e h w
    · exact (DiskCovering.N28.Lower.B16.FlatAlternative.excludes_inner_excess A hp h16 R H hQ ho h9 h3 e h w).elim

end DiskCovering.N28.Lower.B16.CentralCandidate
