module

public import DiskCovering.N23.Lower.Classification.EarRimPorts
public import DiskCovering.N23.Lower.Classification.B15UnselectedCapThreeFan
public import DiskCovering.N23.Lower.Classification.R1EarEnergy

@[expose] public section

/-! A non-root-neighbor shallow site in a full-charge single-deep star
is the unique original ear of one patch face. The two rim edges at the
ear are exactly that patch's two ports, with their original orientation.
Applied to a centered single-cap three-fan this binds both extreme
owners to one physical patch, one phase, and one root/ear chord energy.
No replacement tip-to-shallow edge is introduced.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

namespace B15Ear
variable {D} (P : D.B15Ear)

/-- The original cap-base shallow site, when not a root neighbor,
is exactly the ear vertex of one patch. Both extreme owners retain
their actual ports on that one face and its root/ear energy constraint. -/
theorem unselected_full_charge_nonneighbor_same_patch (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (hnot : ¬VoronoiAdjacent D.center S.site (P.third 0)) :
    ∃ f : PatchFace D S,∃ j k : Fin 2,
      earVertex D S f=P.third 0 ∧ j≠k ∧
      chargeOwner D S hz (.inr (f,j))=P.index 14 ∧
      chargeOwner D S hz (.inr (f,k))=P.index 3 ∧
      sqDist (D.center (other f.val 0)) (D.center (other f.val 1))+
        (max (length (vsub (D.center S.site) (D.center (P.third 0)))-2*D.rho) 0)^2≤
        4*D.rho^2 := by
  obtain ⟨i,_,hleft,hright,_,hbase,_,_⟩ :=
    P.unselected_full_charge_same_shallow_cluster S hz hfull hdis
  have hfi : Fintype.card (Charge D S)=D.centralShell.card :=
    hfull.trans D.centralBoundary_size
  have hnoti : ¬VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i) := by
    rw [←hbase]
    exact hnot
  obtain ⟨f,j,k,hv,hjk,hj,hk⟩ := full_charge_nonneighbor_patch_ports D S
    (D.fifteen_owner_central_counts P.boundary).2.1 hfi hz i hnoti
  have hv0 : earVertex D S f=P.third 0 := hv.trans hbase.symm
  refine ⟨f,j,k,hv0,hjk,?_,?_,?_⟩
  · change D.supportOwner (portEdge D S hz f.val j)=P.index 14
    rw [hj]
    exact hleft
  · change D.supportOwner (portEdge D S hz f.val k)=P.index 3
    rw [hk]
    exact hright
  · have he := ear_chord_energy D S f
    unfold earChordEnergy at he
    rw [hv0] at he
    exact he

/-- The two endpoint capacities share the SAME actual patch phase.
The finite two-port identity does not make two independent maximizers
or duplicate the original patch face. -/
theorem unselected_full_charge_nonneighbor_patch_capacity (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (hnot : ¬VoronoiAdjacent D.center S.site (P.third 0)) :
    ∃ f : PatchFace D S,earVertex D S f=P.third 0 ∧
      edgeView D S f.val≤
        (J U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)) (edgePhase D S f.val)+
         J U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3)) (edgePhase D S f.val))/2 := by
  obtain ⟨f,j,k,hv,hjk,hl,hr,_⟩ :=
    P.unselected_full_charge_nonneighbor_same_patch S hz hfull hdis hnot
  have hset : ({j,k} : Finset (Fin 2))=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hjk])
  have hsum (a : Fin 2→ℝ) : a 0+a 1=a j+a k := by
    calc
      _=∑ t : Fin 2,a t := by rw [Fin.sum_univ_two]
      _=a j+a k := by rw [←hset];simp [hjk]
  have hc := patch_capacity D S hz f
  change edgeView D S f.val≤
    (J U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inr (f,0)))) (edgePhase D S f.val)+
     J U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inr (f,1)))) (edgePhase D S f.val))/2 at hc
  rw [hsum (fun t=>J U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inr (f,t)))) (edgePhase D S f.val)),hl,hr] at hc
  exact ⟨f,hv,hc⟩

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
