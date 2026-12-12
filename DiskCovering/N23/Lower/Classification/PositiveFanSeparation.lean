module

public import DiskCovering.N23.Lower.Classification.B15Fans

@[expose] public section

/-! Positive cap-free fans overlap only at neighboring support owners.
Every last owner is represented as the first edge owner of the next fan;
the original fanPosition injection supplies all separation. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem positive_fan_owner_position (hq : D.outsideCentral.card=0)
    (hpos : ∀ i,0<D.fanLength i) (i : Fin D.centralBoundary.size)
    (o : Fin D.B) (ho : o∈D.fanOwners hq i) :
    ∃ p : (Σ j : Fin D.centralBoundary.size,Fin (D.fanLength j)),
      D.fanPosition hq p=o ∧ (p.1=i ∨ p.1=finRotate D.centralBoundary.size i) := by
  obtain ⟨k,_,hk⟩:=Finset.mem_image.mp ho
  by_cases hlt : k.val<D.fanLength i
  · refine ⟨⟨i,⟨k.val,hlt⟩⟩,?_,Or.inl rfl⟩
    change D.fanOwner hq i (Fin.castSucc ⟨k.val,hlt⟩)=o
    have he : Fin.castSucc (⟨k.val,hlt⟩ : Fin (D.fanLength i))=k := Fin.ext rfl
    rw [he]
    exact hk
  · have hlast : k=Fin.last (D.fanLength i) := Fin.ext (by have hb:=k.isLt; rw [Fin.val_last]; omega)
    let j:=finRotate D.centralBoundary.size i
    let z : Fin (D.fanLength j):=⟨0,hpos j⟩
    refine ⟨⟨j,z⟩,?_,Or.inr rfl⟩
    change D.fanOwner hq j z.castSucc=o
    have hz : z.castSucc=(0 : Fin (D.fanLength j+1)) := Fin.ext rfl
    rw [hz,D.fanOwner_first]
    rw [hlast,D.fanOwner_last] at hk
    simpa only [j,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply] using hk

theorem positive_fans_intersection_indices (hq : D.outsideCentral.card=0)
    (hc : D.capCount=0) (hpos : ∀ i,0<D.fanLength i)
    {i j : Fin D.centralBoundary.size} {o : Fin D.B}
    (hi : o∈D.fanOwners hq i) (hj : o∈D.fanOwners hq j) :
    i=j ∨ finRotate D.centralBoundary.size i=j ∨
      finRotate D.centralBoundary.size j=i := by
  obtain ⟨p,hp,hpi⟩:=D.positive_fan_owner_position hq hpos i o hi
  obtain ⟨q,hq',hqj⟩:=D.positive_fan_owner_position hq hpos j o hj
  have he:=congrArg Sigma.fst (D.fanPosition_injective hq hc (hp.trans hq'.symm))
  rcases hpi with hpi | hpi <;> rcases hqj with hqj | hqj
  · exact Or.inl (hpi.symm.trans (he.trans hqj))
  · exact Or.inr (Or.inr (hqj.symm.trans (he.symm.trans hpi)))
  · exact Or.inr (Or.inl (hpi.symm.trans (he.trans hqj)))
  · exact Or.inl ((finRotate D.centralBoundary.size).injective
      (hpi.symm.trans (he.trans hqj)))

theorem positive_nonadjacent_fans_disjoint (hq : D.outsideCentral.card=0)
    (hc : D.capCount=0) (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size)
    (hne : i≠j) (hij : finRotate D.centralBoundary.size i≠j)
    (hji : finRotate D.centralBoundary.size j≠i) :
    Disjoint (D.fanOwners hq i) (D.fanOwners hq j) := by
  apply Finset.disjoint_left.mpr
  intro o hi hj
  rcases D.positive_fans_intersection_indices hq hc hpos hi hj with h | h | h
  · exact hne h
  · exact hij h
  · exact hji h

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
