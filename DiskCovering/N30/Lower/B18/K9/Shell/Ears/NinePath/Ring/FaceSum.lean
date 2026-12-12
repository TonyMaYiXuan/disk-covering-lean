module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.FaceChart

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

theorem triangle_count :(triangles K.g K.p).card=38:=by
  have H:=Mesh.shape K.legal
  have ids : (triangles K.g K.p).image Mesh.Tri.names=Mesh.sets K.g K.p:=by
    ext T
    simp [triangles,Mesh.sets]
  have small:=(Mesh.all K.g K.p).toFinset_card_le
  have large:=Finset.card_image_le (s:=triangles K.g K.p) (f:=Mesh.Tri.names)
  rw [ids,H.2.2] at large
  change (triangles K.g K.p).card≤_ at small
  rw [H.2.1] at small
  omega

def originalFace (hb : M.diagram.B=18) (two : ears M.diagram=2) (t : Mesh.Tri):M.diagram.Face:=
  if h:t∈Mesh.all K.g K.p then (installed_mesh K hb two t h).choose else K.inner.choose

theorem face_at (hb : M.diagram.B=18) (two : ears M.diagram=2) (t : Mesh.Tri) (h : t∈triangles K.g K.p) :
    originalFace K hb two t∈DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.remaining M.diagram ∧ (originalFace K hb two t).val=labels K t:=by
  have mem:=List.mem_toFinset.mp h
  simpa only [originalFace,dite_eq_left mem] using (installed_mesh K hb two t mem).choose_spec

theorem replace_faces (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2) (a : M.diagram.Face→ℝ) :
    (∑t∈triangles K.g K.p,a (originalFace K hb two t))=∑f∈DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.remaining M.diagram,a f:=by
  let F:=originalFace K hb two
  let T:=triangles K.g K.p
  have all : T.image F=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.remaining M.diagram:=by
    ext f
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp h
      exact (face_at K hb two t ht).1
    · intro h
      obtain ⟨t,ht,lab⟩:=every_face K hm hb two f h
      have mem : t∈T:=List.mem_toFinset.mpr ht
      exact Finset.mem_image.mpr ⟨t,mem,Subtype.ext ((face_at K hb two t mem).2.trans lab.symm)⟩
  have inj : Set.InjOn F T:=Finset.card_image_iff.mp (by
    rw [all,DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.remaining,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      show Fintype.card M.diagram.Face=M.diagram.faces.card from Fintype.card_coe _,triangle_count K]
    change M.diagram.faces.card-ears M.diagram=38
    have :=(diagram_faces M.diagram).2
    omega)
  rw [←all,Finset.sum_image inj]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
