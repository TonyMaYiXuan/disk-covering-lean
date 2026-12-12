module

public import DiskCovering.N29.Lower.B15.Four.CutPhysical
public import DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def Share (f g : Finset (Fin n)) := ∃ u∈f,∃ v∈f,u≠v ∧ u∈g ∧ v∈g

/-- Any predicate stable across two common actual vertices propagates
across the original face family of the block. -/
theorem propagate (A : Autonomous d mark r D.labels Q) (attach : n<(positiveOwners d).card+Q.card+4)
    (p : Finset (Fin n)→Prop)
    (step : ∀ f∈onBlock D.labels.1 Q,∀ g∈onBlock D.labels.1 Q,Share f g → p f → p g)
    {f g} (first : f∈onBlock D.labels.1 Q) (last : g∈onBlock D.labels.1 Q) (hit : p f) : p g := by
  obtain ⟨_,_,_,_,e,_,root,ha,faces,_,hs,_,nodes⟩:=A.samples 1 zero_lt_one
  have counts : (interiorSites e).card+(positiveOwners d).card=n := by
    simpa [interiorSites,ha.boundary_labels] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (unitBoundaryCells e))
  have deep:=Geometry.CentralPatch.CentralRootBlock.all_deep_in_originalBlock ha.normalized ha.privatePoints root (by rw [nodes];omega)
  have many : 3≤(originalBlock root).card:=by rw [nodes];have:=A.ten;omega
  have mk (x : VoronoiFace e) (sub : x.val⊆originalBlock root) : x.val∈onBlock D.labels.1 Q :=
    Finset.mem_filter.mpr ⟨faces ▸ x.property,nodes ▸ sub⟩
  let U : VoronoiFace e:=⟨f,faces.symm ▸ (Finset.mem_filter.mp first).1⟩
  let V : VoronoiFace e:=⟨g,faces.symm ▸ (Finset.mem_filter.mp last).1⟩
  exact Geometry.CentralPatch.CentralPatchFacePropagation.all_faces ha.normalized root hs deep many (fun x=>p x.val)
    (fun x ix y iy u v ne ux vx uy vy=>step _ (mk x ix) _ (mk y iy) ⟨u,ux,v,vx,ne,uy,vy⟩)
    U V (nodes.symm ▸ (Finset.mem_filter.mp first).2) (nodes.symm ▸ (Finset.mem_filter.mp last).2) hit

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
