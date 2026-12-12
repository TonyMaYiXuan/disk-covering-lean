module

public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenInstall
public import DiskCovering.N30.Lower.Classification.B17Profile.Path.Rim
public import DiskCovering.N30.Lower.B16.StarFaceGeometry
meta import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenInstall
meta import DiskCovering.N30.Lower.Classification.B17Profile.Path.Rim
meta import DiskCovering.N30.Lower.B16.StarFaceGeometry

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

abbrev Site := Fin 24
abbrev Tile := Finset Site
def innerIndex : Vertex ↪ Site := (finSumFinEquiv : Vertex≃Fin 13).toEmbedding.trans
  ⟨Fin.castAdd 11,Fin.castAdd_injective 13 11⟩
def shellIndex (i : Rim) := innerIndex (.inl i)
def deepIndex (d : Deep) := innerIndex (.inr d)
def outerIndex (i : Rim) : Site := Fin.natAdd 13 i
def cap (i : Rim) : Tile:={shellIndex i,shellIndex (i+1),outerIndex i}
def innerFaces (m : Fin 1038) := (Whole.Eleven.ElevenGraph.triangles (base m)).image (Finset.image innerIndex)
def collarFaces := Finset.univ.image cap
def tiles (m : Fin 1038) := innerFaces m∪collarFaces

private theorem count_cap : Function.Injective cap ∧ ∀i : Rim,(cap i).card=3:=by decide +kernel

theorem has_outer (i : Rim) : outerIndex i∈cap i:=by simp [cap]
theorem separate (m : Fin 1038) : Disjoint (innerFaces m) collarFaces:=by
  apply Finset.disjoint_left.mpr
  intro t hi ho
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ho
  obtain ⟨s,_,eq⟩:=Finset.mem_image.mp hi
  obtain ⟨j,_,bad⟩:=Finset.mem_image.mp (eq.symm ▸ has_outer i)
  have diff : ∀(x : Vertex) (y : Rim),innerIndex x≠outerIndex y:=by decide +kernel
  exact diff _ _ bad

private theorem countAll : ∀r : Fin 1038,(Whole.Eleven.ElevenGraph.triangles (base r)).card=13:=by native_decide

theorem triangle_count (r : Fin 1038) : (Whole.Eleven.ElevenGraph.triangles (base r)).card=13:=countAll r

theorem size (m : Fin 1038) : (innerFaces m).card=13 ∧ collarFaces.card=11 ∧ (tiles m).card=24:=by
  have a : (innerFaces m).card=13:=by rw [innerFaces,Finset.card_image_of_injective _ (Finset.image_injective innerIndex.injective),triangle_count]
  have b : collarFaces.card=11:=by rw [collarFaces,Finset.card_image_of_injective _ count_cap.1];decide
  exact ⟨a,b,by rw [tiles,Finset.card_union_of_disjoint (separate m),a,b]⟩

def portEquiv (p : Placement) : Rim ≃ Rim := (if p.back then Equiv.addRight (1:Rim) else Equiv.refl _).trans p.rimEquiv
theorem port_ends (p : Placement) (i : Rim) :
    ({p.site i,p.site (i+1)} : Finset Rim)={portEquiv p i,portEquiv p i+1}:=by
  change _={p.rimEquiv ((if p.back then Equiv.addRight (1:Rim) else Equiv.refl _) i),_}
  cases b:p.back
  · simp [portEquiv,b,site_equiv,Whole.Eleven.ElevenCatalog.Placement.site,add_assoc]
  · have a : p.start-(i+1)+1=p.start-i:=by abel
    simp [portEquiv,b,site_equiv,Whole.Eleven.ElevenCatalog.Placement.site,a,Finset.pair_comm]

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2) (p : Placement)

def coord : Site→Fin M.diagram.m := fun x => Fin.addCases (motive := fun _ => Fin M.diagram.m)
  (fun i : Fin 13=>Whole.Eleven.ElevenCatalog.name M P hk two p (finSumFinEquiv.symm i))
  (fun i : Rim=>P.support ((portEquiv p i).cast hk.symm)) x

theorem inner_coord (a : Vertex) : coord M P hk two p (innerIndex a)=Whole.Eleven.ElevenCatalog.name M P hk two p a:=by
  dsimp only [coord,innerIndex]
  change Fin.addCases (motive:=fun _=>Fin M.diagram.m) _ _ (Fin.castAdd 11 (finSumFinEquiv a))=_
  rw [Fin.addCases_left,Equiv.symm_apply_apply]

theorem cap_coord (i : Rim) : (cap i).image (coord M P hk two p)=(P.outsideFace ((portEquiv p i).cast hk.symm)).val:=by
  let u:=portEquiv p i
  have step : P.vertex ((u+1).cast hk.symm)=P.vertex (finRotate P.size (u.cast hk.symm)):=congrArg P.vertex (rim_step M P hk u)
  have pair:=congrArg (Finset.image (shell M P hk)) (port_ends p i)
  simp only [Finset.image_insert,Finset.image_singleton] at pair
  have sites (j : Rim) : coord M P hk two p (shellIndex j)=shell M P hk (p.site j):=by
    rw [shellIndex,inner_coord];change shell M P hk (p.rimEquiv j)=_;rw [site_equiv]
  have support : coord M P hk two p (outerIndex i)=P.support (u.cast hk.symm):=Fin.addCases_right _
  rw [cap,Finset.image_insert,Finset.image_insert,Finset.image_singleton,sites,sites,support,P.outside_vertices]
  have e:=congrArg (fun s : Finset (Fin M.diagram.m)=>s∪{P.support (u.cast hk.symm)}) pair
  change _={P.vertex (u.cast hk.symm),P.vertex (finRotate P.size (u.cast hk.symm)),P.support (u.cast hk.symm)}
  simpa only [u,shell,step,Finset.insert_union,Finset.singleton_union] using e

theorem complex (whole : originalBlock M.root=Q M.diagram) (H : Original M P hk two)
    (located : Whole.Eleven.ElevenCatalog.Placed (g M P hk two) p) :
    let v:=coord M P hk two p
    (innerFaces p.model).image (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q M.diagram) ∧
    collarFaces.image (Finset.image v)=(layer M.diagram (Q M.diagram) 2).image Subtype.val:=by
  let v:=coord M P hk two p
  constructor
  · have compose : Finset.image v∘Finset.image innerIndex=Finset.image (Whole.Eleven.ElevenCatalog.name M P hk two p):=by
      funext s;simp only [Function.comp_apply,Finset.image_image]
      rw [show v∘⇑innerIndex=Whole.Eleven.ElevenCatalog.name M P hk two p from funext (inner_coord M P hk two p)]
    rw [innerFaces,Finset.image_image,compose]
    exact Whole.Eleven.ElevenCatalog.true_complex M P hk two H p located
  · have outer:=(Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole).trans (congrArg (fun S=>layer M.diagram S 2) whole)
    rw [←outer,collarFaces,Finset.image_image,Finset.image_image]
    have z (i : Rim) : (cap i).image v=(P.outsideFace ((portEquiv p i).cast hk.symm)).val:=cap_coord M P hk two p i
    ext t
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨i,h⟩=>⟨_,(z i).symm.trans h⟩,fun ⟨j,h⟩=>⟨(portEquiv p).symm (j.cast hk),by rw [z];simpa using h⟩⟩

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2) (p : Placement)
local notation "v" => coord M P hk two p

def original (t : Tile) : M.diagram.Face :=
  if h:t.image v∈M.diagram.faces then ⟨_,h⟩ else P.outsideFace ((0:Rim).cast hk.symm)

def classSet (m : Fin 1038) (central : Bool) := if central then innerFaces m else collarFaces

theorem core_image {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (layer D (Q D) 3).image Subtype.val=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (Q D):=by
  ext s;constructor
  · intro h
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp h
    have ct:=(Finset.mem_filter.mp hf).2
    have e : f.val∩Q D=f.val:=Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.card f,ct])
    exact Finset.mem_filter.mpr ⟨f.property,Finset.inter_eq_left.mp e⟩
  · intro h
    obtain ⟨hf,hq⟩:=Finset.mem_filter.mp h
    let f : D.Face:=⟨s,hf⟩
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [Finset.inter_eq_left.mpr hq];exact f.card⟩,rfl⟩

structure Chart : Prop where
  face : ∀t∈tiles p.model,(original M P hk two p t).val=t.image v
  separate : Set.InjOn (original M P hk two p) (tiles p.model)
  central : (innerFaces p.model).image (original M P hk two p)=layer M.diagram (Q M.diagram) 3
  collar : collarFaces.image (original M P hk two p)=layer M.diagram (Q M.diagram) 2
  distinct : ∀t∈tiles p.model,Set.InjOn v t

theorem chart (whole : originalBlock M.root=Q M.diagram) (H : Original M P hk two)
    (located : Whole.Eleven.ElevenCatalog.Placed (g M P hk two) p) : Chart M P hk two p:=by
  let D:=M.diagram;let m:=p.model;let project:=Finset.image v;let f:=original M P hk two p
  let F (b : Bool):=layer D (Q D) (if b then 3 else 2)
  have ⟨a,b⟩:=complex M P hk two p whole H located
  have raw (w : Bool) : (classSet m w).image project=(F w).image Subtype.val:=by
    cases w
    · exact b
    · exact a.trans (core_image D).symm
  have either (t : Tile) (ht : t∈tiles m) : ∃w : Bool,t∈classSet m w:=by
    rcases Finset.mem_union.mp ht with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have contained (w : Bool) : classSet m w⊆tiles m:=by
    cases w
    · exact Finset.subset_union_right
    · exact Finset.subset_union_left
  have faces (t : Tile) (ht : t∈tiles m) : (f t).val=project t:=by
    obtain ⟨w,hw⟩:=either t ht
    have ht':=Finset.mem_image_of_mem project hw
    rw [raw] at ht'
    obtain ⟨t',_,e⟩:=Finset.mem_image.mp ht'
    have actual : project t∈D.faces:=e ▸ t'.property
    dsimp only [D,project] at actual
    dsimp only [f,original,project]
    exact congrArg Subtype.val (dite_eq_left actual)
  have covers (w : Bool) : (classSet m w).image f=F w:=by
    apply Finset.image_injective (f:=Subtype.val) Subtype.val_injective
    rw [Finset.image_image,←raw w]
    exact Finset.image_congr (fun t ht=>faces t ((contained w) ht))
  have card (w : Bool) : (F w).card=(classSet m w).card:=by
    cases w
    · have eq:=(Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole).trans (congrArg (fun S=>layer M.diagram S 2) whole)
      change (layer D (Q D) 2).card=collarFaces.card
      rw [←eq,Finset.card_image_of_injective _ (rim_faces_injective M P),Finset.card_univ,Fintype.card_fin,hk,(size m).2.1]
    · change (layer D (Q D) 3).card=(innerFaces m).card
      have e:=Whole.Eleven.ElevenCatalog.true_complex M P hk two H p located
      have inj : Function.Injective (Whole.Eleven.ElevenCatalog.name M P hk two p):=(distinct M P hk two).comp p.vertices.injective
      rw [Classification.B17Profile.SeventeenProfile.core_card,←e,Finset.card_image_of_injective _ (Finset.image_injective inj),
        triangle_count,(size m).1]
  have noOverlap : Disjoint (F true) (F false):=by
    apply Finset.disjoint_left.mpr
    intro t x y
    have a:=(Finset.mem_filter.mp x).2;have b:=(Finset.mem_filter.mp y).2
    change (t.val∩Q D).card=3 at a;change (t.val∩Q D).card=2 at b;omega
  have inject : Set.InjOn f (tiles m):=by
    apply Finset.card_image_iff.mp
    have ct : Finset.image f (innerFaces m)=F true:=covers true
    have cf : Finset.image f collarFaces=F false:=covers false
    rw [tiles,Finset.image_union,ct,cf,Finset.card_union_of_disjoint noOverlap,
      card true,card false,Finset.card_union_of_disjoint (DeepFlux.separate m)]
    rfl
  refine ⟨faces,inject,covers true,covers false,?_⟩
  intro t ht
  apply Finset.card_image_iff.mp
  have ft:=faces t ht
  dsimp only [project] at ft
  rw [←ft,(f t).card]
  rcases Finset.mem_union.mp ht with h|h
  · obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp h
    rw [Finset.card_image_of_injective _ innerIndex.injective,((Whole.Eleven.ElevenGraph.triangles_iff _ _).mp hs).1]
  · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact ((by decide +kernel : ∀j : Rim,(cap j).card=3) i).symm

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
