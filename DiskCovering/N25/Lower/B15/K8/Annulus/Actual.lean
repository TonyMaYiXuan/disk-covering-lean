module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi K9.Exterior.NineExterior
open DoubleFan.Balanced (Site Anchor)

def Listed (k : Fin 342) (stars : Array Star) : Prop :=
  ∃ group ∈ starBlocks, (k,stars) ∈ group.val

theorem adjacencies_impossible {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    {k : Fin 342} {stars : Array Star} (listed : Listed k stars)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (label : Site → Fin C.m)
    (owner : ∀ a, ∀ i ∈ ownerPair a,
      DoubleFan.Balanced.HasOwner C (originalIndex C hB m a) (label i))
    (near : ∀ f : Fin (catalog k).val.stars, (stars[f.val]!).Actual C label) : False := by
  obtain ⟨group,_,mem⟩ := listed
  have ok := List.all_eq_true.mp group.property _ mem
  exact K9.Exterior.NineExterior.impossible (catalog k).val.pairs (catalog k).property
    (ofNeighbors C hB (catalog k).val stars ok m label owner near)

/-- The original center numbering, with an independently chosen shell rotation,
may be sent to any one of the eight-shell charts. All rays of each positive
star must terminate on mutually adjacent or coincident original disks. -/
def Physical {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15) : Prop :=
  ∃ (hd : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.center).card=2) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (b : Fin 8) (first : Bool) (moved : Site → Site) (k : Fin 342) (stars : Array Star),
    Listed k stars ∧ (∀ a, ∀ i ∈ ownerPair a, moved i ∈ ownerPair a) ∧
    ∀ f : Fin (catalog k).val.stars, (stars[f.val]!).Actual C
      (fun i => DoubleFan.Balanced.siteRaw C hB hd m b first (moved i))

theorem physical_impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15}
    (p : Physical C hB) : False := by
  obtain ⟨hd,m,b,first,moved,k,stars,listed,ends,near⟩ := p
  apply adjacencies_impossible C hB listed m _ _ near
  intro a i hi
  exact DoubleFan.Balanced.sites_owner C hB hd m b first a _ (ends a i hi)

end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus
