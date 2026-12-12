module

public import DiskCovering.N18.Lower.Classification.CapFanCompatibility
public import DiskCovering.N18.Lower.Classification.ActualFanLedger
public import DiskCovering.N18.Lower.Classification.PhysicalSiteLabeling

@[expose] public section

/-! An exhaustive physical face partition.  Every set below consists of
original actual face vertex sets; the later labeling step only applies a
single site bijection to this identity. -/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

def physicalIIIFaces : Finset (Finset (Vertex P)) :=
  (Finset.univ.filter (III P)).image Subtype.val

def physicalCapFaces (L : RawInnerLabeling P) (f : BBIFace P) :
    Finset (Finset (Vertex P)) :=
  (Finset.univ.filter (fun g : Face P => (actualDecoratedRootCap P L f).coeff g≠0)).image
    Subtype.val

def physicalFanFaces (L : RawInnerLabeling P) (i : Fin L.branch.k) :
    Finset (Finset (Vertex P)) :=
  {(L.circleSupport P ((finRotate L.branch.k).symm i)).val.val} ∪
    (Finset.univ.biUnion fun j : Fin ((actualMixedFan P L i).bbi P).length =>
      let f : BBIFace P := ⟨(actualMixedFan P L i).bbiFace P j,
        (actualMixedFan P L i).bbiFace_BBI P j⟩
      insert f.val.val.val (physicalCapFaces P L f))

theorem physical_fan_face_actual (L : RawInnerLabeling P) (i : Fin L.branch.k)
    {s : Finset (Vertex P)} (hs : s∈physicalFanFaces P L i) :
    ∃ f : Face P, f.val=s := by
  rcases Finset.mem_union.mp hs with hs | hs
  · exact ⟨(L.circleSupport P ((finRotate L.branch.k).symm i)).val,
      (Finset.mem_singleton.mp hs).symm⟩
  · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hs
    rcases Finset.mem_insert.mp hj with hj | hj
    · exact ⟨((actualMixedFan P L i).bbiFace P j).val,hj.symm⟩
    · obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hj
      exact ⟨f,hf⟩

theorem actual_face_III_or_mixed_or_BBB (f : Face P) :
    III P f ∨ IsMixed P f ∨ BBB P f := by
  by_cases ho : ∃ b∈f.val, b∈P.diagram.toPreparedCover.boundaryOwners
  · by_cases hi : ∃ v∈f.val, v∈P.innerSites
    · exact Or.inr (Or.inl ⟨hi,ho⟩)
    · right
      right
      intro v hv
      by_contra hn
      exact hi ⟨v,hv,(inner_iff_not_outer P v).2 hn⟩
  · left
    apply Finset.disjoint_left.mpr
    intro b hbf hbo
    exact ho ⟨b,hbf,hbo⟩

theorem physical_face_partition (L : RawInnerLabeling P) :
    Finset.univ.image (fun f : Face P => f.val)=
      physicalIIIFaces P ∪ Finset.univ.biUnion (physicalFanFaces P L) := by
  apply Finset.Subset.antisymm
  · intro s hs
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hs
    rcases actual_face_III_or_mixed_or_BBB P f with hIII | hmixed | hBBB
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hIII⟩,rfl⟩)
    · apply Finset.mem_union_right
      let q : MixedFace P := ⟨f,hmixed⟩
      by_cases hBII : IsBII P f
      · obtain ⟨i,hi⟩ := (L.BII_iff_circleSupport P q).1 hBII
        apply Finset.mem_biUnion.mpr
        refine ⟨finRotate L.branch.k i,Finset.mem_univ _,?_⟩
        apply Finset.mem_union_left
        rw [Equiv.symm_apply_apply]
        exact Finset.mem_singleton.mpr (congrArg (fun q : MixedFace P => q.val.val) hi)
      · obtain ⟨i,hi,_⟩ := L.BBI_unique_fan P q hBII
        obtain ⟨j,hj,hget⟩ := List.getElem_of_mem hi
        let j' : Fin ((actualMixedFan P L i).bbi P).length := ⟨j,hj⟩
        have hj' : (actualMixedFan P L i).bbiFace P j'=q := by
          rw [ActualMixedFan.bbiFace_eq_get]
          exact hget
        refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_union_right _ ?_⟩
        refine Finset.mem_biUnion.mpr ⟨j',Finset.mem_univ _,?_⟩
        apply Finset.mem_insert.mpr
        left
        exact congrArg (fun q : MixedFace P => q.val.val) hj'.symm
    · apply Finset.mem_union_right
      obtain ⟨q,hq⟩ := decorated_caps_cover_BBB P L f hBBB
      obtain ⟨i,hi,_⟩ := L.BBI_unique_fan P q.val q.property
      obtain ⟨j,hj,hget⟩ := List.getElem_of_mem hi
      let j' : Fin ((actualMixedFan P L i).bbi P).length := ⟨j,hj⟩
      have hq' : (⟨(actualMixedFan P L i).bbiFace P j',
          (actualMixedFan P L i).bbiFace_BBI P j'⟩ : BBIFace P)=q := by
        apply Subtype.ext
        change (actualMixedFan P L i).bbiFace P j' = q.val
        rw [ActualMixedFan.bbiFace_eq_get]
        exact hget
      refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_union_right _ ?_⟩
      refine Finset.mem_biUnion.mpr ⟨j',Finset.mem_univ _,Finset.mem_insert_of_mem ?_⟩
      rw [hq']
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,rfl⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,hf⟩
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨f,hf⟩ := physical_fan_face_actual P L i hi
      exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,hf⟩

/-- The inner piece in this partition is exactly the already retained
whole III table, transported by the same inner-site labels. -/
theorem physical_III_labeled (L : RawInnerLabeling P) (O : Fin L.branch.B ≃ Fin P.boundary.count) :
    (physicalIIIFaces P).image (fun f => f.image (fun v => ((L.siteLabel O).symm v).val))=
      (DiskCovering.N18.Lower.Classification.Census.tableSets (L.core P)).image (fun f => f.image (fun v => L.branch.B+v)) := by
  rw [RawInnerLabeling.core,DiskCovering.N18.Lower.Classification.Census.tableSets_finiteFaceTable]
  simp only [physicalIIIFaces,actualInnerFaceSets,Finset.image_image]
  apply Finset.image_congr
  intro f hf
  have hIII := (Finset.mem_filter.mp hf).2
  change f.val.image (fun v => ((L.siteLabel O).symm v).val) =
    (f.val.image (innerLabelValue P L.innerLabel)).image (fun v => L.branch.B+v)
  rw [Finset.image_image]
  apply Finset.image_congr
  intro v hv
  have hi : v∈P.innerSites := III_vertex_inner P f hIII v hv
  let j := L.innerLabel.symm ⟨v,hi⟩
  have hsite := L.siteLabel_inner O j
  have hv' : (L.innerLabel j).val=v := by simp only [j,Equiv.apply_symm_apply]
  rw [hv'] at hsite
  have hindex : (L.siteLabel O).symm v=⟨L.branch.B+j.val,by
      have := j.isLt
      have := L.label_count
      omega⟩ :=
    (L.siteLabel O).symm_apply_eq.mpr hsite.symm
  change ((L.siteLabel O).symm v).val = L.branch.B + innerLabelValue P L.innerLabel v
  rw [hindex]
  simp only [innerLabelValue,dite_eq_left hi,j]

end
end DiskCovering.N18.Lower.Classification.ActualDisk
