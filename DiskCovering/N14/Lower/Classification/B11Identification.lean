module

public import DiskCovering.N14.Lower.Classification.B11Normalization
public import DiskCovering.N14.Lower.Classification.FramedRing
public import DiskCovering.N14.Lower.Classification.FaceCount
public import DiskCovering.N14.Lower.Classification.TenModels

@[expose] public section

/-! All fifteen faces in a normalized B11 table are produced from the
same original diagram: its one inner face, three guarded faces, every
actual isolated ear, and each genuine boundary or ear-bridge BBI face.
The actual face count turns this injection into the complete bijection. -/
namespace DiskCovering.N14.Lower.Classification.NormalizedB11
open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N14.Lower.Classification.SmallCore DiskCovering.N14.Lower.Classification.ModelTransport DiskCovering.N14.Lower.Classification.ModelInput DiskCovering.N14.Lower.Classification.TableIdentification
noncomputable section

variable {ρ : ℝ} {D : ActualBoundaryData ρ} (N : NormalizedB11 D)

theorem owner_ne {u v : Fin 11} (h : u ≠ v) :
    D.cycle.owner (N.frame.index u) ≠ D.cycle.owner (N.frame.index v) :=
  fun he => h (N.frame.index_injective (D.cycle.owner_injective he))

theorem inner_ne_owner (j : Fin 3) (u : Fin 11) :
    N.inner j ≠ D.cycle.owner (N.frame.index u) := by
  intro h
  exact N.inner_inside j (h.symm ▸ D.cycle.owner_boundary _)

theorem face_from_members (F : D.prepared.toPreparedCover.Face)
    (u v : Fin 11) (j : Fin 3) (huv : u ≠ v)
    (hu : D.cycle.owner (N.frame.index u)∈F.val)
    (hv : D.cycle.owner (N.frame.index v)∈F.val) (hj : N.inner j∈F.val) :
    F.val=({u.val,v.val,11+j.val} : Finset ℕ).image (siteAt N.site) := by
  have hf := F.eq_three_members (N.owner_ne huv)
    (N.inner_ne_owner j u).symm (N.inner_ne_owner j v).symm hu hv hj
  simp only [Finset.image_insert,Finset.image_singleton,N.siteAt_outer,N.siteAt_inner]
  exact hf

theorem inner_face : ∃F : D.prepared.toPreparedCover.Face,
    F.val=({11,12,13} : Finset ℕ).image (siteAt N.site) := by
  refine ⟨DiskCovering.N14.Lower.Classification.B11Faces.innerFace N.small N.boundary_eq,?_⟩
  rw [DiskCovering.N14.Lower.Classification.B11Faces.innerFace_val N.core N.small N.boundary_eq]
  have h0 : siteAt N.site 11=N.inner 0 := N.siteAt_inner 0
  have h1 : siteAt N.site 12=N.inner 1 := N.siteAt_inner 1
  have h2 : siteAt N.site 13=N.inner 2 := N.siteAt_inner 2
  simp only [Finset.image_insert,Finset.image_singleton,h0,h1,h2]
  have hperm : ∀ c : Fin 3,
      ({DiskCovering.N14.Lower.Classification.Normalization344.rotate c 0,DiskCovering.N14.Lower.Classification.Normalization344.rotate c 1,
        DiskCovering.N14.Lower.Classification.Normalization344.rotate c 2} : Finset (Fin 3))={0,1,2} := by decide +kernel
  have hset := congrArg (fun S : Finset (Fin 3) => S.image N.core.label) (hperm N.cut)
  simpa only [Finset.image_insert,Finset.image_singleton,inner] using hset.symm

theorem ear_face (e : Fin 11) (he : e∈N.frame.ears) :
    ∃F : D.prepared.toPreparedCover.Face,
      F.val=({(e.val+10)%11,e.val,(e.val+1)%11} : Finset ℕ).image (siteAt N.site) := by
  have hreal := (N.frame.mem_ears e).1 he
  refine ⟨D.earFace N.small N.boundary_eq (N.frame.index e) hreal,?_⟩
  change _=({(DiskCovering.N14.Lower.Classification.EarPatterns.previous e).val,e.val,(DiskCovering.N14.Lower.Classification.EarPatterns.next e).val} : Finset ℕ).image _
  simp only [Finset.image_insert,Finset.image_singleton,N.siteAt_outer]
  rw [D.earFace_val,N.frame.index_previous,N.frame.index_next]
  cases hr : N.frame.reversed <;>
    simp only [Bool.false_eq_true,ite_false,ite_true]
  ext v
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem guarded_face (j : Fin 3) :
    ∃F : D.prepared.toPreparedCover.Face,
      F.val=({DiskCovering.N14.Lower.Classification.EarSchema.guard j,11+(j.val+2)%3,11+j.val} : Finset ℕ).image (siteAt N.site) := by
  let p : Fin 3 := ⟨(j.val+2)%3,by omega⟩
  have hleft : N.core.label (N.guardPermutation j)=N.inner p := by
    rw [N.guardPermutation_apply]
    rfl
  have hnext : DiskCovering.N14.Lower.Classification.B11Faces.next (N.guardPermutation j)=DiskCovering.N14.Lower.Classification.Normalization344.rotate N.cut j := by
    apply Fin.ext
    have hj := j.isLt
    have hc := N.cut.isLt
    simp only [guardPermutation,Equiv.trans_apply,DiskCovering.N14.Lower.Classification.Normalization344.rotateEquiv,
      Equiv.coe_fn_mk,DiskCovering.N14.Lower.Classification.Normalization344.rotate,DiskCovering.N14.Lower.Classification.B11Faces.next,DiskCovering.N14.Lower.Classification.SmallCore.next]
    omega
  have hright : N.core.label (DiskCovering.N14.Lower.Classification.B11Faces.next (N.guardPermutation j))=N.inner j := by
    rw [hnext]
    rfl
  refine ⟨DiskCovering.N14.Lower.Classification.B11Faces.guardFace N.core (N.guardPermutation j),?_⟩
  have hguard := N.guardBinding.at_guard j
  change (N.core.edge (N.guardPermutation j)).guard=N.frame.index (DiskCovering.N14.Lower.Classification.ElevenOwnerFrame.guardIndex j)
    at hguard
  rw [DiskCovering.N14.Lower.Classification.B11Faces.guardFace_val,hleft,hright,hguard]
  change _=({(DiskCovering.N14.Lower.Classification.ElevenOwnerFrame.guardIndex j).val,11+p.val,11+j.val} : Finset ℕ).image _
  simp only [Finset.image_insert,Finset.image_singleton,N.siteAt_outer,N.siteAt_inner]
  ext v
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem adjacent_bbi (j : Fin 3) (u : Fin 11)
    (hstart : DiskCovering.N14.Lower.Classification.EarSchema.guard j ≤ u.val) (hstop : u.val+1 ≤ DiskCovering.N14.Lower.Classification.EarSchema.guard j+DiskCovering.N14.Lower.Classification.EarSchema.count j)
    (hu : u∉N.frame.ears) (hv : DiskCovering.N14.Lower.Classification.EarPatterns.next u∉N.frame.ears) :
    ∃F : D.prepared.toPreparedCover.Face,
      F.val=({u.val,(u.val+1)%11,11+j.val} : Finset ℕ).image (siteAt N.site) := by
  let F := D.ringFace N.small N.boundary_eq (N.frame.edgeIndex u)
  have hni : ¬D.IsEar (N.frame.index u) := fun h => hu ((N.frame.mem_ears u).2 h)
  have hnj : ¬D.IsEar (N.frame.index (DiskCovering.N14.Lower.Classification.EarPatterns.next u)) :=
    fun h => hv ((N.frame.mem_ears _).2 h)
  have hend := N.frame.ringFace_endpoints N.small u hni hnj
  have hw := N.word_on_block j u ⟨hstart,by omega⟩
  have hinner := D.ringInner_mem N.small N.boundary_eq (N.frame.edgeIndex u)
  rw [hw] at hinner
  have hne : u ≠ DiskCovering.N14.Lower.Classification.EarPatterns.next u := by
    intro h
    have he := congrArg Fin.val h
    have hu := u.isLt
    dsimp only [DiskCovering.N14.Lower.Classification.EarPatterns.next] at he
    omega
  exact ⟨F,N.face_from_members F u (DiskCovering.N14.Lower.Classification.EarPatterns.next u) j hne hend.1 hend.2 hinner⟩

theorem skipped_bbi (j : Fin 3) (u : Fin 11)
    (hstart : DiskCovering.N14.Lower.Classification.EarSchema.guard j ≤ u.val) (hstop : u.val+2 ≤ DiskCovering.N14.Lower.Classification.EarSchema.guard j+DiskCovering.N14.Lower.Classification.EarSchema.count j)
    (hmid : DiskCovering.N14.Lower.Classification.EarPatterns.next u∈N.frame.ears) :
    ∃F : D.prepared.toPreparedCover.Face,
      F.val=({u.val,(u.val+2)%11,11+j.val} : Finset ℕ).image (siteAt N.site) := by
  let e := N.frame.index (DiskCovering.N14.Lower.Classification.EarPatterns.next u)
  have he : D.IsEar e := (N.frame.mem_ears _).1 hmid
  let F := D.bridgeFace N.small N.boundary_eq e he
  have hring := N.frame.ringFace_across_ear N.small u he
  have hend := N.frame.bridgeFace_endpoints N.small u he
  have hw := N.word_on_block j u ⟨hstart,by omega⟩
  have hinner := D.ringInner_mem N.small N.boundary_eq (N.frame.edgeIndex u)
  rw [hw,hring] at hinner
  have hne : u ≠ DiskCovering.N14.Lower.Classification.EarPatterns.next (DiskCovering.N14.Lower.Classification.EarPatterns.next u) := by
    intro h
    have he := congrArg Fin.val h
    have hu := u.isLt
    dsimp only [DiskCovering.N14.Lower.Classification.EarPatterns.next] at he
    omega
  have hv : (DiskCovering.N14.Lower.Classification.EarPatterns.next (DiskCovering.N14.Lower.Classification.EarPatterns.next u)).val=(u.val+2)%11 := by
    have hu := u.isLt
    dsimp only [DiskCovering.N14.Lower.Classification.EarPatterns.next]
    omega
  have hf := N.face_from_members F u (DiskCovering.N14.Lower.Classification.EarPatterns.next (DiskCovering.N14.Lower.Classification.EarPatterns.next u)) j hne
    hend.1 hend.2 hinner
  exact ⟨F,by simpa only [hv] using hf⟩

variable (key : List ℕ) (hkey : ∀v : Fin 11,v∈N.frame.ears ↔ v.val∈key)
variable (M : Model 11 15) (hcheck : DiskCovering.N14.Lower.Classification.EarSchema.check M key=true)

include hkey hcheck in
theorem actual_rows (i : Fin 15) :
    ∃F : D.prepared.toPreparedCover.Face,F.val=rowImage M N.site i := by
  have hs := (DiskCovering.N14.Lower.Classification.EarSchema.sound hcheck).2.2.2.1 i
  rcases hs with hs|hs|hs|hs|hs
  · obtain ⟨F,hF⟩ := N.inner_face
    exact ⟨F,by simpa only [rowImage,hs] using hF⟩
  · obtain ⟨e,he,hrow⟩ := hs
    obtain ⟨F,hF⟩ := N.ear_face e ((hkey e).2 he)
    exact ⟨F,by simpa only [rowImage,hrow] using hF⟩
  · obtain ⟨j,hrow⟩ := hs
    obtain ⟨F,hF⟩ := N.guarded_face j
    exact ⟨F,by simpa only [rowImage,hrow] using hF⟩
  · obtain ⟨j,u,hstart,hstop,hu,hv,hrow⟩ := hs
    have hnu : u∉N.frame.ears := fun h => hu ((hkey u).1 h)
    have hnv : DiskCovering.N14.Lower.Classification.EarPatterns.next u∉N.frame.ears := fun h => hv ((hkey _).1 h)
    obtain ⟨F,hF⟩ := N.adjacent_bbi j u hstart hstop hnu hnv
    exact ⟨F,by simpa only [rowImage,hrow] using hF⟩
  · obtain ⟨j,u,hstart,hstop,_,_,hm,hrow⟩ := hs
    have hmid : DiskCovering.N14.Lower.Classification.EarPatterns.next u∈N.frame.ears := (hkey _).2 hm
    obtain ⟨F,hF⟩ := N.skipped_bbi j u hstart hstop hmid
    exact ⟨F,by simpa only [rowImage,hrow] using hF⟩

def rows : DiskCovering.N14.Lower.Classification.TableIdentification.Rows (D := D) M where
  valid := (DiskCovering.N14.Lower.Classification.EarSchema.sound hcheck).1
  site := N.site
  distinct := (DiskCovering.N14.Lower.Classification.EarSchema.sound hcheck).2.2.2.2
  face_card := D.face_card_eleven N.small N.boundary_eq
  actual := N.actual_rows key hkey M hcheck

def identification : OrientedModelIdentification D M :=
  (N.rows key hkey M hcheck).identification (Or.inr rfl) N.boundary_eq
    N.frame.start N.frame.reversed N.site_outer N.site_outer_exact

def realization : FullModelRealization D M := (N.identification key hkey M hcheck).realization N.small

end
end DiskCovering.N14.Lower.Classification.NormalizedB11

namespace DiskCovering.N14.Lower.Classification
open DiskCovering.N14.Lower.Classification.ModelInput
noncomputable section

/-- Every actual eleven-owner competitor gives one original B11 full
model. All geometric exclusions, ear keys and angle budgets have producers
from that same competitor. -/
theorem classified_eleven {ρ : ℝ} (D : ActualBoundaryData ρ)
    (hρ : ρ < radiusMajorant) (hB : D.boundaryCount=11) : TenModels D := by
  let N := normalize_eleven D hρ hB
  obtain ⟨key,hkey,hactual⟩ := N.ear_key
  obtain ⟨row,hrow,hrowkey,hfaces,htransport⟩ := ear_row_exists key hkey
  have hcheck : EarSchema.check row.source key=true := by
    simpa only [hrowkey] using EarSchema.row_check hrow
  let R := N.realization key hactual row.source hcheck
  exact TenModels.of_ear_row row hrow (R.transport row.transport htransport)

end
end DiskCovering.N14.Lower.Classification
