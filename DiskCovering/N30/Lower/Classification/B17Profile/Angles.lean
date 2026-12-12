module

public import DiskCovering.N30.Lower.Classification.B17Profile.RimFaces

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def sector (Q : Finset (Fin D.m)) (f : D.Face) : ℝ := ∑ z∈Q,angleAt z f
def layer (Q : Finset (Fin D.m)) (k : ℕ) : Finset D.Face :=
  Finset.univ.filter fun f => (f.val∩Q).card=k

theorem sector_on (Q : Finset (Fin D.m)) (f : D.Face) :
    sector D Q f=∑ z∈f.val∩Q,angleAt z f := by
  symm
  apply Finset.sum_subset Finset.inter_subset_right
  intro z hz hn
  have absent : z∉f.val := fun hf => hn (Finset.mem_inter.mpr ⟨hf,hz⟩)
  simp [angleAt,absent]

theorem face_angles (f : D.Face) : (∑ z∈f.val,angleAt z f)=Real.pi := by
  let a:=f.labels 0
  let b:=f.labels 1
  let c:=f.labels 2
  have ab : a≠b:=f.labels.injective.ne (by decide : (0:Fin 3)≠1)
  have bc : b≠c:=f.labels.injective.ne (by decide : (1:Fin 3)≠2)
  have ac : a≠c:=f.labels.injective.ne (by decide : (0:Fin 3)≠2)
  have ha:=f.labels_mem 0
  have hb:=f.labels_mem 1
  have hc:=f.labels_mem 2
  have he:=face_vertices_of_three D.normalizedCover f ab ac bc ha hb hc
  rw [he,Finset.sum_insert (by simp [ab,ac]),Finset.sum_pair bc]
  rw [named_angle ha hb hc ab ac bc,named_angle hb hc ha bc ab.symm ac.symm,
    named_angle hc ha hb ac.symm bc.symm ab]
  simpa only [add_assoc, vertexAngle] using DiskCovering.Geometry.Basic.TriangleChordAngles.triangle_angle_sum
    (D.normalizedCover.no_three_collinear a b c ab bc ac)

theorem core_card (Q : Finset (Fin D.m)) :
    (layer D Q 3).card=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card := by
  have he : (layer D Q 3).image Subtype.val = DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q := by
    ext s
    constructor
    · intro hs
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hs
      have count:=(Finset.mem_filter.mp hf).2
      have eq : f.val∩Q=f.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.card f,count])
      exact Finset.mem_filter.mpr ⟨f.property,Finset.inter_eq_left.mp eq⟩
    · intro hs
      obtain ⟨hf,hQ⟩:=Finset.mem_filter.mp hs
      let f : D.Face:=⟨s,hf⟩
      refine Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      rw [Finset.inter_eq_left.mpr hQ]
      exact f.card
  rw [←he,Finset.card_image_of_injective _ Subtype.val_injective]

private theorem sector_local (Q : Finset (Fin D.m)) (f : D.Face) :
    sector D Q f =
       (if f∈layer D Q 3 then Real.pi else 0) +
       (if f∈layer D Q 2 then Real.pi-sector D (Finset.univ\Q) f else 0) +
       (if f∈layer D Q 1 then sector D Q f else 0) := by
  let k:=(f.val∩Q).card
  have hk : k≤3:=(Finset.card_le_card Finset.inter_subset_left).trans f.card.le
  have split : sector D (Finset.univ\Q) f+sector D Q f=Real.pi := by
    change (∑ i∈Finset.univ\Q,angleAt i f)+(∑ i∈Q,angleAt i f)=_
    rw [Finset.sum_sdiff (Finset.subset_univ Q)]
    change sector D Finset.univ f=_
    rw [sector_on,Finset.inter_univ,face_angles]
  simp only [layer,Finset.mem_filter,Finset.mem_univ,true_and]
  change sector D Q f = (if k=3 then Real.pi else 0)+
    (if k=2 then Real.pi-sector D (Finset.univ\Q) f else 0)+(if k=1 then sector D Q f else 0)
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with h|h|h|h
  · have he : f.val∩Q=∅:=Finset.card_eq_zero.mp h
    simp [h,sector_on,he]
  · simp [h]
  · simp [h]
    linarith only [split]
  · have he : f.val∩Q=f.val:=Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
      change f.val.card≤k; rw [f.card,h])
    simpa [h,sector_on,he] using face_angles D f

variable {ρ : ℝ} (M : StrictModel ρ)

/-- The selected angles belong to the actual triangles of the annulus. Every
SOO contributes its one interior angle, every SSO its one outer angle. OOO
triangles are permitted and contribute zero to the interior angle account. -/
theorem flux (P : Data M.diagram.center (originalBlock M.root))
    (hall : originalBlock M.root=interiorSites M.diagram.center) :
    let Q:=originalBlock M.root
    (∑ f∈layer M.diagram Q 1, sector M.diagram Q f)-
      (∑ f∈layer M.diagram Q 2,sector M.diagram (Finset.univ\Q) f)=2*Real.pi := by
  let D:=M.diagram
  let Q:=originalBlock M.root
  change (∑ f∈layer D Q 1, sector D Q f)-(∑ f∈layer D Q 2,sector D (Finset.univ\Q) f)=_
  have total : (∑ f:D.Face,sector D Q f)=(Q.card:ℝ)*(2*Real.pi) := by
    unfold sector
    rw [Finset.sum_comm]
    have h (i : Fin D.m) (hi : i∈Q) : (∑ f:D.Face,angleAt i f)=2*Real.pi :=
      all_angles D.normalizedCover (mem_interiorSites.mp (originalBlock_subset M.root hi))
        (Finset.subset_univ _)
    exact (Finset.sum_congr rfl h).trans (by simp)
  have cardFaces:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover M.root M.deep
    (show deepSites D.center⊆Q by dsimp only [Q]; rw [hall]; exact Finset.sdiff_subset)
    ((by decide : 3≤11).trans M.block_size) P
  have shellCount : (layer D Q 2).card=P.size:=two_count M P hall
  have count : (layer D Q 3).card+(layer D Q 2).card+2=2*Q.card := by
    rwa [core_card,shellCount]
  have countR : ((layer D Q 3).card:ℝ)+((layer D Q 2).card:ℝ)+2=2*(Q.card:ℝ) := by exact_mod_cast count
  have h : (∑ f : D.Face, sector D Q f) =
      ∑ f : D.Face, ((if f∈layer D Q 3 then Real.pi else 0) +
        (if f∈layer D Q 2 then Real.pi-sector D (Finset.univ\Q) f else 0) +
        (if f∈layer D Q 1 then sector D Q f else 0)) :=
    Finset.sum_congr rfl (fun f _ => sector_local D Q f)
  rw [total] at h
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
  linarith only [h,congrArg (fun t : ℝ => t*Real.pi) countR]

end
end DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
