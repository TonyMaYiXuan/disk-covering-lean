module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.OwnerChart
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Shapes

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan B15.PositiveCells.ShellFan B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {whole : originalBlock M.root=Q M.diagram} {span : MixedSpan M.diagram} {A : TwoCuts M.diagram span}
variable {C : Slots M P whole A} {hk : P.size=9} (K : CoreChart C hk)

private theorem bounded (T : Finset ℕ) (h : T∈Mesh.sets K.g K.p) : ∀v∈T,v<30:=by
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨a,b,c,_⟩:=(Mesh.shape K.legal).1 t ht
  intro v hv
  rcases (show v=t.a ∨ v=t.b ∨ v=t.c by simpa only [Mesh.Tri.names,Finset.mem_insert,Finset.mem_singleton] using hv) with rfl|rfl|rfl
  · exact a
  · exact b
  · exact c

private theorem face_count (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2) :
    (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.remaining M.diagram).card=38:=by
  have count:=(diagram_faces M.diagram).2
  rw [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.remaining,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    show Fintype.card M.diagram.Face=M.diagram.faces.card from Fintype.card_coe _]
  change M.diagram.faces.card-ears M.diagram=38
  omega

theorem face_image (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2) :
    (Mesh.sets K.g K.p).image (Finset.image (source K))=(DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.remaining M.diagram).image Subtype.val:=by
  let T:=Mesh.sets K.g K.p
  have one {x y : ℕ} (hx : x<30) (hy : y<30) (e : source K x=source K y) : x=y:=
    source_eq_of_lt K hb hx hy e
  have inj : Set.InjOn (Finset.image (source K)) T:=by
    intro a ha b hb' e
    ext v
    constructor
    · intro h
      have m : source K v∈b.image (source K):=e ▸ Finset.mem_image_of_mem _ h
      obtain ⟨w,mw,k⟩:=Finset.mem_image.mp m
      exact (one (bounded K _ hb' _ mw) (bounded K _ ha _ h) k) ▸ mw
    · intro h
      have m : source K v∈a.image (source K):=e.symm ▸ Finset.mem_image_of_mem _ h
      obtain ⟨w,mw,k⟩:=Finset.mem_image.mp m
      exact (one (bounded K _ ha _ mw) (bounded K _ hb' _ h) k) ▸ mw
  apply Finset.eq_of_subset_of_card_le
  · intro F hF
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hF
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨f,hf,actual⟩:=installed_mesh K hb two t ht
    refine Finset.mem_image.mpr ⟨f,hf,?_⟩
    simpa only [labels,Mesh.Tri.names,Finset.image_insert,Finset.image_singleton] using actual
  · rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injOn inj,face_count hm hb two,
      (Mesh.shape K.legal).2.2]

theorem every_face (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (f : M.diagram.Face) (member : f∈DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.remaining M.diagram) :
    ∃t∈Mesh.all K.g K.p,f.val=labels K t:=by
  have matchSet:=Finset.mem_image_of_mem (f:=Subtype.val) member
  rw [←face_image K hm hb two] at matchSet
  obtain ⟨T,hT,e⟩:=Finset.mem_image.mp matchSet
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hT)
  exact ⟨t,ht,by simpa only [labels,Mesh.Tri.names,Finset.image_insert,Finset.image_singleton] using e.symm⟩

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
