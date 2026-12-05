module

public import DiskCovering.N18.Lower.Classification.CapFanPhysicalRows
public import DiskCovering.N18.Lower.Classification.ActualTotalFaces
public import DiskCovering.N18.Lower.Classification.LiteralFaceTable
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
The final literal-table identity.  The physical partition proves existence
and exhaustiveness of every row.  Euler and the exact cap triangle counts
then prove that no actual face is repeated.  Canonical sorting consequently
preserves the complete list, including every BBB triangle.
-/

namespace DiskCovering.N18.Classification.ActualDisk

open scoped BigOperators Classical
open UnitDiskVoronoi FiniteDirectedCycles
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

def siteFaceCode (label : Fin 18 ≃ Vertex P) (f : Face P) : Finset Nat :=
  f.val.image (fun v => (label.symm v).val)

theorem siteFaceCode_injective (label : Fin 18 ≃ Vertex P) :
    Function.Injective (siteFaceCode P label) := by
  have hinj : Function.Injective (fun v : Vertex P => (label.symm v).val) := by
    intro u v h
    exact label.symm.injective (Fin.ext h)
  intro f g h
  apply Subtype.ext
  ext v
  constructor
  · intro hv
    have hm : (label.symm v).val∈siteFaceCode P label f :=
      Finset.mem_image.mpr ⟨v,hv,rfl⟩
    rw [h] at hm
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hm
    exact hinj he ▸ hw
  · intro hv
    have hm : (label.symm v).val∈siteFaceCode P label g :=
      Finset.mem_image.mpr ⟨v,hv,rfl⟩
    rw [← h] at hm
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hm
    exact hinj he ▸ hw

theorem siteFaceCode_card (label : Fin 18 ≃ Vertex P) (f : Face P) :
    (siteFaceCode P label f).card=3 := by
  have hinj : Function.Injective (fun v : Vertex P => (label.symm v).val) := by
    intro u v h
    exact label.symm.injective (Fin.ext h)
  exact (Finset.card_image_of_injective _ hinj).trans f.card

theorem actualFaceSets_card (label : Fin 18 ≃ Vertex P) :
    (actualFaceSets P label).card=Fintype.card (Face P) := by
  exact (Finset.card_image_of_injective Finset.univ (siteFaceCode_injective P label)).trans
    Finset.card_univ

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

def rawFaceRows (fans : Census.Fans) : Census.Faces :=
  (L.core P).map (fun f => f.map (fun v => L.branch.B+v)) ++
    Census.attachFans L.branch.B L.branch.k 0 0 fans

theorem rawFaceRows_length (fans : Census.Fans)
    (hcaps : ∀ fan∈fans, ∀ c∈fan, Census.CapDissection (L.branch.B-11) c)
    (hlen : fans.length=L.branch.k) (htotal : Census.totalWeight fans=L.branch.B) :
    (L.rawFaceRows P fans).length=34-L.branch.B := by
  have hb : L.branch.B-11≤2 := by
    have hB := L.boundary_branches P
    rw [L.boundary_count] at hB
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
    omega
  have hcore := (Census.small_core_data L.branch_mem L.dissection).1
  have hsize := L.label_count
  have hk := L.circle_length_ge_five P
  rw [rawFaceRows,List.length_append,List.length_map,
    Census.attachFans_length hb fans hcaps,hlen,htotal]
  change (L.core P).length+_=_
  change (L.core P).length=_ at hcore
  rw [hcore]
  omega

theorem rawFaceRows_rows_three (fans : Census.Fans)
    (hcaps : ∀ fan∈fans, ∀ c∈fan, Census.CapDissection (L.branch.B-11) c)
    {f : Census.Face} (hf : f∈L.rawFaceRows P fans) : f.length=3 := by
  have hb : L.branch.B-11≤2 := by
    have hB := L.boundary_branches P
    rw [L.boundary_count] at hB
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
    omega
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    simpa only [List.length_map] using ((Census.small_core_data L.branch_mem L.dissection).2 g hg).1
  · exact Census.attachFans_rows_three hb fans hcaps hf

theorem actualFaceSets_eq_raw_tableSets
    (O : Fin L.branch.B ≃ Fin P.boundary.count) (fans : Census.Fans)
    (hlen : fans.length=L.branch.k)
    (hfan : ∀ i : Fin L.branch.k,
      (physicalFanFaces P L i).image (fun f => f.image (fun v => ((L.siteLabel O).symm v).val))=
        Census.tableSets (Census.fanAttachment L.branch.B L.branch.k i.val
          (Census.CapFanGuardCount.fanPrefix fans i.val) (fans.getD i.val []))) :
    actualFaceSets P (L.siteLabel O)=Census.tableSets (L.rawFaceRows P fans) := by
  let code : Vertex P→Nat := fun v => ((L.siteLabel O).symm v).val
  have hactual : actualFaceSets P (L.siteLabel O)=
      (Finset.univ.image (fun f : Face P => f.val)).image (fun f => f.image code) := by
    rw [Finset.image_image]
    rfl
  have houter :
      (Finset.univ.biUnion (physicalFanFaces P L)).image (fun f => f.image code)=
        Census.tableSets (Census.attachFans L.branch.B L.branch.k 0 0 fans) := by
    rw [Census.tableSets_attachFans]
    ext s
    constructor
    · intro hs
      obtain ⟨f,hf,hfs⟩ := Finset.mem_image.mp hs
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hf
      have him : s∈(physicalFanFaces P L i).image (fun f => f.image code) :=
        Finset.mem_image.mpr ⟨f,hi,hfs⟩
      rw [hfan i] at him
      let j : Fin fans.length := ⟨i.val,by omega⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨j,Finset.mem_univ _,?_⟩
      have hget : fans.getD i.val [] = fans.get j := List.getD_eq_get fans [] j
      simpa only [Nat.zero_add,hget] using him
    · intro hs
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hs
      let i : Fin L.branch.k := ⟨j.val,by omega⟩
      have hget : fans.getD i.val [] = fans.get j := List.getD_eq_get fans [] j
      have him : s∈Census.tableSets (Census.fanAttachment L.branch.B L.branch.k i.val
          (Census.CapFanGuardCount.fanPrefix fans i.val) (fans.getD i.val [])) := by
        simpa only [Nat.zero_add,hget] using hj
      rw [← hfan i] at him
      obtain ⟨f,hf,hfs⟩ := Finset.mem_image.mp him
      exact Finset.mem_image.mpr
        ⟨f,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hf⟩,hfs⟩
  rw [hactual,physical_face_partition P L,Finset.image_union,physical_III_labeled P L O,
    houter,rawFaceRows,Census.tableSets_append,Census.tableSets_map]

/-- Euler supplies the uniqueness part of the literal physical table.
All triangles were bound above before this counting argument is applied. -/
theorem literal_full_face_table
    (O : Fin L.branch.B ≃ Fin P.boundary.count) (fans : Census.Fans)
    (hcaps : ∀ fan∈fans, ∀ c∈fan, Census.CapDissection (L.branch.B-11) c)
    (hlen : fans.length=L.branch.k) (htotal : Census.totalWeight fans=L.branch.B)
    (hfan : ∀ i : Fin L.branch.k,
      (physicalFanFaces P L i).image (fun f => f.image (fun v => ((L.siteLabel O).symm v).val))=
        Census.tableSets (Census.fanAttachment L.branch.B L.branch.k i.val
          (Census.CapFanGuardCount.fanPrefix fans i.val) (fans.getD i.val []))) :
    Census.finiteFaceTable (actualFaceSets P (L.siteLabel O))=
      rawModelFaces L.branch.B L.branch.k (L.core P) fans := by
  let fs := L.rawFaceRows P fans
  have hsets := L.actualFaceSets_eq_raw_tableSets P O fans hlen hfan
  have hrows : ∀ f∈fs, f.Nodup := by
    intro f hf
    have hflen : f.length=3 := L.rawFaceRows_rows_three P fans hcaps hf
    have hfm : f.toFinset∈Census.tableSets fs :=
      Finset.mem_image.mpr ⟨f,List.mem_toFinset.mpr hf,rfl⟩
    rw [← hsets] at hfm
    obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hfm
    have hfcard : f.toFinset.card=3 := by
      rw [← hg]
      exact siteFaceCode_card P (L.siteLabel O) g
    exact Census.list_nodup_of_toFinset_card f (hfcard.trans hflen.symm)
  have hfaces : (fs.map List.toFinset).Nodup := by
    apply Census.list_nodup_of_toFinset_card
    have htotalFaces := L.actual_total_face_count P
    have hcard := actualFaceSets_card P (L.siteLabel O)
    rw [hsets] at hcard
    have hlen' := L.rawFaceRows_length P fans hcaps hlen htotal
    have hset : (fs.map List.toFinset).toFinset=Census.tableSets fs := by
      simp only [Census.list_toFinset_map,Census.tableSets]
    rw [hset,List.length_map,hcard,htotalFaces,L.boundary_count]
    exact hlen'.symm
  change Census.finiteFaceTable (actualFaceSets P (L.siteLabel O))=Census.faceCode fs
  rw [hsets,← Census.tableSets_faceCode]
  exact Census.literal_face_table_roundtrip fs hrows hfaces

end RawInnerLabeling
end
end DiskCovering.N18.Classification.ActualDisk
