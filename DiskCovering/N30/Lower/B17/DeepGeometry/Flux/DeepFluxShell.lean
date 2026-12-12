module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxLocal
public import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepExit

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2) (p : Whole.Eleven.ElevenCatalog.Placement)
local notation "D" => M.diagram
local notation "v" => coord M P hk two p
local notation "f" => original M P hk two p

def meeting (m : Fin 1038) (i : Site) := (tiles m).filter fun t=>i∈t

theorem inner_fiber (a : Vertex) (i : Site) : v i=v (innerIndex a) ↔ i=innerIndex a:=by
  refine Fin.addCases (m:=13) (n:=11) ?_ ?_ i
  · intro j
    let b : Vertex:=finSumFinEquiv.symm j
    have id : innerIndex b=Fin.castAdd 11 j:=congrArg (Fin.castAdd 11) (Equiv.apply_symm_apply _ j)
    rw [←id,inner_coord,inner_coord]
    exact ((distinct M P hk two).comp p.vertices.injective).eq_iff.trans innerIndex.injective.eq_iff.symm
  · intro j
    have named : v (Fin.natAdd 13 j)=P.support ((portEquiv p j).cast hk.symm):=Fin.addCases_right _
    have outer : v (Fin.natAdd 13 j)∉Q D:=by
      rw [named];exact fun h=>(mem_interiorSites.mp h) (P.support_outer _)
    have inside : v (innerIndex a)∈Q D:=by rw [inner_coord];exact owned M P hk two _
    exact ⟨fun h=>(outer (h.symm ▸ inside)).elim,congrArg v⟩

theorem shell_name (j : Rim) : v (shellIndex j)=P.vertex ((p.site j).cast hk.symm):=by
  rw [shellIndex,inner_coord];change shell M P hk (p.rimEquiv j)=_;rw [Whole.Eleven.ElevenCatalog.site_equiv]

def receiver {n : ℕ} (h : n=11) (q : Whole.Eleven.ElevenCatalog.Placement) (j : Rim) := (q.site j).cast h.symm

theorem retained_at (T : Chart M P hk two p) (a : Vertex) :
    (meeting p.model (innerIndex a)).image f=
      (B16.StarFaceGeometry.star M.diagram.center (v (innerIndex a)))∩(layer D (Q D) 3∪layer D (Q D) 2):=by
  have image : (tiles p.model).image f=layer D (Q D) 3∪layer D (Q D) 2:=by
    rw [tiles,Finset.image_union,T.central,T.collar]
  have inside {t : Tile} (ht : t∈tiles p.model) : v (innerIndex a)∈(f t).val ↔ innerIndex a∈t:=by
    rw [T.face _ ht,Finset.mem_image]
    exact ⟨fun ⟨i,h,e⟩=>(inner_fiber M P hk two p a i).mp e ▸ h,fun h=>⟨_,h,rfl⟩⟩
  ext g
  rw [←image,Finset.mem_inter]
  constructor
  · intro h;obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨valid,has⟩:=Finset.mem_filter.mp ht
    exact ⟨(mem_star _ _).mpr ((inside valid).mpr has),Finset.mem_image_of_mem _ valid⟩
  · rintro ⟨has,there⟩
    obtain ⟨t,valid,rfl⟩:=Finset.mem_image.mp there
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨valid,(inside valid).mp ((mem_star _ _).mp has)⟩,rfl⟩

variable (whole : originalBlock M.root=Q M.diagram)

def outsideAt (s : Fin P.size) :=
  Finset.univ.image (atom M P whole s)

theorem outside_at (s : Fin P.size) :
    outsideAt M P whole s=(B16.StarFaceGeometry.star M.diagram.center (P.vertex s))∩layer D (Q D) 1:=by
  have ofSite (j : Fin P.size) (k : Fin (B15.PositiveCells.ShellFan.width M P whole j)) :
      P.vertex j∈(atom M P whole j k).val:=by rw [(atom_incidence M P whole j k).1];simp
  have inside (j : Fin P.size) : P.vertex j∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem j)).1
  ext g;constructor
  · intro h;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_inter.mpr ⟨(mem_star _ _).mpr (ofSite s j),(atom_incidence M P whole s j).2.1⟩
  · intro h;obtain ⟨hit,l1⟩:=Finset.mem_inter.mp h
    obtain ⟨⟨j,k⟩,atG⟩:=(entries M P whole).surjective (⟨g,l1⟩ : ↑(layer D (Q D) 1))
    have names : atom M P whole j k=g:=congrArg Subtype.val atG
    have n : (g.val∩Q D).card=1:=(Finset.mem_filter.mp l1).2
    have same : j=s:=P.vertex.injective (Finset.card_le_one.mp n.le _ (Finset.mem_inter.mpr ⟨names ▸ ofSite j k,inside j⟩)
      _ (Finset.mem_inter.mpr ⟨(mem_star _ _).mp hit,inside s⟩))
    subst j;exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,names⟩

theorem outside_count (s : Fin P.size) :
    (outsideAt M P whole s).card=B15.PositiveCells.ShellFan.width M P whole s:=by
  have inj : Function.Injective (atom M P whole s):=by
    intro j k eq
    have same : (⟨s,j⟩ : Port M P whole)=⟨s,k⟩:=(entries M P whole).injective (Subtype.ext eq)
    simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using same
  rw [outsideAt,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

theorem star_split (T : Chart M P hk two p) (j : Rim) :
    let z:=shellIndex j
    let inner:=(meeting p.model z).image f
    let ext:=outsideAt M P whole (receiver hk p j)
    Disjoint inner ext ∧ inner∪ext=B16.StarFaceGeometry.star M.diagram.center (v z):=by
  let z:=shellIndex j
  let s:=receiver hk p j
  have eq : v z=P.vertex s:=shell_name M P hk two p j
  have interior : v z∈Q D:=eq.symm ▸ (whole ▸ (Finset.mem_inter.mp (P.vertex_mem s)).1)
  change Disjoint ((meeting p.model (innerIndex (.inl j))).image f) (outsideAt M P whole s) ∧
    (meeting p.model (innerIndex (.inl j))).image f ∪ outsideAt M P whole s = B16.StarFaceGeometry.star M.diagram.center (v z)
  rw [retained_at M P hk two p T,outside_at M P whole s,←eq]
  constructor
  · apply Finset.disjoint_left.mpr
    intro g i o
    have one : (g.val∩Q D).card=1:=(Finset.mem_filter.mp (Finset.mem_inter.mp o).2).2
    rcases Finset.mem_union.mp (Finset.mem_inter.mp i).2 with h|h <;> have n:=(Finset.mem_filter.mp h).2 <;> omega
  · ext g
    simp only [Finset.mem_union,Finset.mem_inter]
    constructor
    · exact fun h=>h.elim And.left And.left
    intro hit
    have pos:=Finset.card_pos.mpr (show (g.val∩Q D).Nonempty from ⟨v z,Finset.mem_inter.mpr ⟨(mem_star _ _).mp hit,interior⟩⟩)
    have lim:=Finset.card_le_card (Finset.inter_subset_left (s₁:=g.val) (s₂:=Q D))
    rw [g.card] at lim
    have cases : (g.val∩Q D).card=3 ∨ (g.val∩Q D).card=2 ∨ (g.val∩Q D).card=1:=by omega
    have part (k : ℕ) (h : (g.val∩Q D).card=k) : g∈layer D (Q D) k:=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rcases cases with h|h|h
    · exact Or.inl ⟨hit,Or.inl (part _ h)⟩
    · exact Or.inl ⟨hit,Or.inr (part _ h)⟩
    · exact Or.inr ⟨hit,part _ h⟩

theorem degree_eq (T : Chart M P hk two p) (j : Rim) :
    (neighbors M.diagram.center (v (shellIndex j))).card=
      (meeting p.model (shellIndex j)).card+B15.PositiveCells.ShellFan.width M P whole (receiver hk p j):=by
  have inside : v (shellIndex j)∈Q D:=by rw [shell_name];exact whole ▸ (Finset.mem_inter.mp (P.vertex_mem _)).1
  obtain ⟨sep,cover⟩:=star_split M P hk two p whole T j
  rw [←star_card M.diagram.normalizedCover (mem_interiorSites.mp inside),←cover,Finset.card_union_of_disjoint sep,
    Finset.card_image_iff.mpr (T.separate.mono (show meeting p.model (shellIndex j)⊆tiles p.model from Finset.filter_subset _ _)),outside_count]

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2) (p : Whole.Eleven.ElevenCatalog.Placement)
local notation "D" => M.diagram
local notation "v" => coord M P hk two p
local notation "face" => original M P hk two p

def closedStar (a : Vertex) : Prop :=
  (meeting p.model (innerIndex a)).image face=B16.StarFaceGeometry.star M.diagram.center (v (innerIndex a))

theorem deep_closed (T : Chart M P hk two p) (d : Deep) : closedStar M P hk two p (.inr d):=
  incident_tiles M P hk two p T d

variable (whole : originalBlock M.root=Q M.diagram)

theorem width_le_steps (j : Rim) :
    B15.PositiveCells.ShellFan.width M P whole (receiver hk p j)≤B18.Planar.B18Actual.RunGeometry.steps M P whole (receiver hk p j):=by
  let s:=receiver hk p j
  let n:=B15.PositiveCells.ShellFan.width M P whole s
  have lo (a : Fin n) : 1≤Classification.EighteenFan.OuterPairs.jump M P whole s a:=by
    unfold Classification.EighteenFan.OuterPairs.jump;split <;> decide
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>lo a)
  rw [B18.Planar.B18Actual.RunGeometry.sum_steps]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at sum
  exact sum

theorem shell_closed (T : Chart M P hk two p) (j : Rim) (zero : B18.Planar.B18Actual.RunGeometry.steps M P whole (receiver hk p j)=0) :
    closedStar M P hk two p (.inl j):=by
  obtain ⟨_,cover⟩:=star_split M P hk two p whole T j
  have width:=width_le_steps M P hk p whole j
  have empty:=Finset.card_eq_zero.mp ((outside_count M P whole (receiver hk p j)).trans (show B15.PositiveCells.ShellFan.width M P whole (receiver hk p j)=0 by omega))
  rw [empty,Finset.union_empty] at cover;exact cover

theorem bounds_at (T : Chart M P hk two p) (a : Vertex) (complete : closedStar M P hk two p a) :
    let i:=innerIndex a;let s:=meeting p.model i
    (∑t∈s,theta M P hk two p t i)=2*Real.pi ∧ ∀k : K11.Star.ElevenLow.Key,s.card=K11.Star.ElevenLow.degree k →
      (∑t∈s,areaAt M P hk two p t)≤((K11.Star.ElevenLow.coefficient k:ℝ)/100000)*∑t∈s,square M P hk two p i t:=by
  let i:=innerIndex a;let s:=meeting p.model i
  have hz : v i∉unitBoundaryCells M.diagram.center:=by
    have inside : v i∈Q D:=by change v (innerIndex a)∈Q D;rw [inner_coord];exact owned M P hk two _
    exact mem_interiorSites.mp inside
  have image : s.image face=B16.StarFaceGeometry.star M.diagram.center (v i):=complete
  have sub : s⊆tiles p.model:=Finset.filter_subset _ _
  have conv (w : M.diagram.Face→ℝ) : (∑t∈s,w (face t))=∑f∈B16.StarFaceGeometry.star M.diagram.center (v i),w f:=by
    rw [←image,Finset.sum_image (T.separate.mono sub)]
  constructor
  · exact (conv (angleAt (v i))).trans (all_angles M.diagram.normalizedCover hz (Finset.Subset.refl _))
  intro k size
  have degree : (neighbors M.diagram.center (v i)).card=K11.Star.ElevenLow.degree k:=by
    rw [←star_card M.diagram.normalizedCover hz,←image,Finset.card_image_iff.mpr (T.separate.mono sub)];exact size
  have bound:=DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxStar.physical M.diagram.normalizedCover hz k degree upperRadius (by norm_num [upperRadius,upperRadiusQ])
  have areaSum : (∑t∈s,areaAt M P hk two p t)=∑f : IncidentFace M.diagram.center (v i),area f.val upperRadius:=
    (conv (fun f=>area f upperRadius)).trans (Finset.sum_subtype _ (fun f=>mem_star f (v i)) _)
  let w (g : M.diagram.Face):=if h:v i∈g.val then (oppositeLength (⟨g,h⟩ : IncidentFace M.diagram.center (v i))/upperRadius)^2 else 0
  have sideSum : (∑t∈s,square M P hk two p i t)=(∑f : IncidentFace M.diagram.center (v i),oppositeLength f^2)/upperRadius^2:=by
    change (∑t∈s,w (face t))=_
    rw [conv,Finset.sum_subtype (B16.StarFaceGeometry.star M.diagram.center (v i)) (fun f=>mem_star f (v i)) w,Finset.sum_div]
    apply Finset.sum_congr rfl;intro f _;simp only [w,dite_eq_left f.property,div_pow]
  rw [areaSum,sideSum,mul_div_assoc'];exact bound

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux

