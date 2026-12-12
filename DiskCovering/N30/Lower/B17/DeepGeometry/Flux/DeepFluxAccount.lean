module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxChart
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxOuter
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxStar

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open Root (upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators
noncomputable section

def floor (ear : Bool) : ℚ := if ear then 2626347023307/107374182400 else 100036553363/4294967296

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2) (p : Placement)
local notation "v" => coord M P hk two p
local notation "face" => original M P hk two p
local notation "D" => M.diagram

theorem deep_name (d : Deep) : v (deepIndex d)=deep M two (p.deepEquiv d):=by
  rw [deepIndex,inner_coord];rfl

theorem deep_fiber (d : Deep) (i : Site) : v i=v (deepIndex d) ↔ i=deepIndex d:=by
  refine Fin.addCases (m:=13) (n:=11) ?_ ?_ i
  · intro j
    let a : Vertex:=finSumFinEquiv.symm j
    have id : innerIndex a=Fin.castAdd 11 j:=congrArg (Fin.castAdd 11) (Equiv.apply_symm_apply _ j)
    rw [←id,deepIndex,inner_coord,inner_coord]
    exact ((distinct M P hk two).comp p.vertices.injective).eq_iff.trans innerIndex.injective.eq_iff.symm
  · intro j
    have off : P.support ((portEquiv p j).cast hk.symm)∉Q D:=fun h=>
      (mem_interiorSites.mp h) (P.support_outer _)
    have outer : v (Fin.natAdd 13 j)=P.support ((portEquiv p j).cast hk.symm):=Fin.addCases_right _
    have no : v (Fin.natAdd 13 j)≠v (deepIndex d):=by
      rw [outer,deep_name];exact fun e=>off (e.symm ▸ (Finset.mem_sdiff.mp (low_mem M two _)).1)
    exact ⟨fun h=>(no h).elim,congrArg v⟩

def tip (i : Site) : Bool := decide (13 ≤ i.val)

theorem outer_fiber (i : Site) : v i∉Q D ↔ tip i=true:=by
  refine Fin.addCases (m:=13) (n:=11) ?_ ?_ i
  · intro j
    have inside : v (Fin.castAdd 11 j)∈Q D:=by
      change Fin.addCases _ _ (Fin.castAdd 11 j)∈Q D;rw [Fin.addCases_left];exact owned M P hk two _
    have off : tip (Fin.castAdd 11 j)=false:=by unfold tip;exact decide_eq_false (by change ¬13≤j.val;omega)
    simp [inside,off]
  · intro j
    have yes : tip (Fin.natAdd 13 j)=true:=decide_eq_true (by change 13≤13+j.val;omega)
    have atOuter : v (Fin.natAdd 13 j)=P.support ((portEquiv p j).cast hk.symm):=Fin.addCases_right _
    rw [yes,atOuter];exact ⟨fun _=>rfl,fun _ h=>(mem_interiorSites.mp h) (P.support_outer _)⟩

def areaAt (t : Tile) := area (face t) upperRadius
def theta (t : Tile) (i : Site) := angleAt (v i) (face t)
def ownerAt (t : Tile) := ∑i∈t,if tip i then theta M P hk two p t i else 0

theorem owner_angles (T : Chart M P hk two p) {t : Tile} (ht : t∈tiles p.model) :
    ownerAt M P hk two p t=sector D (Finset.univ\Q D) (face t):=by
  rw [sector_on]
  let s:=t.filter fun i=>tip i=true
  have e : (face t).val∩(Finset.univ\Q D)=s.image v:=by
    rw [T.face _ ht];ext x
    simp only [Finset.mem_inter,Finset.mem_image,Finset.mem_sdiff,Finset.mem_univ,true_and,s,Finset.mem_filter]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,off⟩;exact ⟨i,⟨hi,(outer_fiber M P hk two p i).mp off⟩,rfl⟩
    · rintro ⟨i,⟨hi,tag⟩,rfl⟩;exact ⟨⟨_,hi,rfl⟩,(outer_fiber M P hk two p i).mpr tag⟩
  rw [e,Finset.sum_image ((T.distinct _ ht).mono (Finset.filter_subset _ _))]
  simp only [Finset.sum_filter,ownerAt,theta]

theorem core_no_owner {t : Tile} (ht : t∈innerFaces p.model) :
    ownerAt M P hk two p t=0:=by
  obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp ht
  apply Finset.sum_eq_zero
  intro i hi;obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hi
  have core : ∀j : Vertex,tip (innerIndex j)=false:=by decide +kernel
  simp only [core,Bool.false_eq_true,ite_false]

theorem compulsory (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q D)
    (T : Chart M P hk two p) (e : Bool) (mark : ears D=if e then 1 else 0) :
    (floor e:ℝ)≤∑t∈tiles p.model,(areaAt M P hk two p t-0.54*ownerAt M P hk two p t):=by
  let C:=innerFaces p.model;let A:=collarFaces
  have Csub : C⊆tiles p.model:=Finset.subset_union_left
  have Asub : A⊆tiles p.model:=Finset.subset_union_right
  have inner : (∑t∈C,(areaAt M P hk two p t-0.54*ownerAt M P hk two p t))=
      ∑f∈layer D (Q D) 3,area f upperRadius:=by
    rw [←T.central,Finset.sum_image (T.separate.mono Csub)]
    exact Finset.sum_congr rfl (fun t ht=>by rw [core_no_owner M P hk two p ht];simp [areaAt])
  have outer : (∑t∈A,(areaAt M P hk two p t-0.54*ownerAt M P hk two p t))=
      ∑f∈layer D (Q D) 2,Ears.Two.TwoEarsTen.High.outer D f:=by
    rw [←T.collar,Finset.sum_image (T.separate.mono Asub)]
    exact Finset.sum_congr rfl (fun t ht=>by rw [owner_angles M P hk two p T (Asub ht)];rfl)
  rw [tiles,Finset.sum_union (DeepFlux.separate p.model),inner,outer]
  cases e with
  | false=>
    have b:=ZeroEar.need M P hm.le hb mark whole (fun _=>0)
    simpa only [floor,Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_ofNat,Ears.Two.TwoEarsTen.Labels.core,
      zero_mul,Finset.sum_const_zero,add_zero] using b
  | true=>
    have b:=OneEar.need M P hm.le hb mark whole (fun _=>0)
    simpa only [floor,eq_self,ite_true,Rat.cast_div,Rat.cast_ofNat,Ears.Two.TwoEarsTen.Labels.core,
      zero_mul,Finset.sum_const_zero,add_zero] using b

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length_sq sqNorm vsub)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralBarrier
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2) (p : Placement)
local notation "v" => coord M P hk two p
local notation "face" => original M P hk two p
local notation "D" => M.diagram

def incident (m : Fin 1038) (d : Deep) := (tiles m).filter fun t=>deepIndex d∈t

def dist (i j : Site) := sqDist (M.diagram.center (v i)) (M.diagram.center (v j))/upperRadius^2

def opposite (t : Tile) (d : Deep) : ℝ :=
  if hit : v (deepIndex d)∈(face t).val then
    (oppositeLength (⟨face t,hit⟩:IncidentFace M.diagram.center (v (deepIndex d)))/upperRadius)^2
  else 0

theorem incident_tiles (T : Chart M P hk two p) (d : Deep) :
    (incident p.model d).image face=B16.StarFaceGeometry.star M.diagram.center (v (deepIndex d)):=by
  ext f
  have hit {t : Tile} (ht : t∈tiles p.model) :
      v (deepIndex d)∈(face t).val ↔ deepIndex d∈t:=by
    rw [T.face _ ht,Finset.mem_image]
    exact ⟨fun ⟨j,h,e⟩=>(deep_fiber M P hk two p d j).mp e ▸ h,
      fun h=>⟨_,h,rfl⟩⟩
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨valid,deep⟩:=Finset.mem_filter.mp ht
    exact (mem_star _ _).mpr ((hit valid).mpr deep)
  · intro h
    have present:=(mem_star _ _).mp h
    have dx : v (deepIndex d)∈deepSites M.diagram.center:=by rw [deep_name];exact low_mem M two _
    have within:=Classification.B17Profile.SeventeenProfile.at_deep D dx present
    rw [←T.central] at within
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp within
    have whole : t∈tiles p.model:=Finset.mem_union_left _ ht
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨whole,(hit whole).mp present⟩,rfl⟩

theorem opposite_named (T : Chart M P hk two p) (d : Deep) (t : Tile) (ht : t∈tiles p.model)
    {a b : Site} (mark : t={deepIndex d,a,b}) (za : deepIndex d≠a) (zb : deepIndex d≠b) (ab : a≠b) :
    opposite M P hk two p t d=dist M P hk two p a b:=by
  let x:=deepIndex d
  have labels : (face t).val={v x,v a,v b}:=by rw [T.face _ ht,mark];simp [x]
  have xmem : x∈t:=by rw [mark];simp [x]
  have aMem : a∈t:=by rw [mark];simp
  have bMem : b∈t:=by rw [mark];simp
  have ax : v a≠v x:=fun h=>za ((T.distinct _ ht aMem xmem h).symm)
  have bx : v b≠v x:=fun h=>zb ((T.distinct _ ht bMem xmem h).symm)
  have ne : v a≠v b:=fun h=>ab (T.distinct _ ht aMem bMem h)
  have hit : v x∈(face t).val:=by rw [labels];simp
  let f : IncidentFace M.diagram.center (v x):=⟨face t,hit⟩
  have one (i : Fin 2) : other f i=v a ∨ other f i=v b:=by
    have mem:=other_mem f i
    change other f i∈(face t).val at mem
    rw [labels] at mem
    simpa only [Finset.mem_insert,Finset.mem_singleton,other_ne f i,false_or] using mem
  have e : oppositeLength f^2=sqDist (M.diagram.center (v a)) (M.diagram.center (v b)):=by
    rcases one 0 with h|h <;> rcases one 1 with k|k
    all_goals first
      | exact ((other_distinct f) (h.trans k.symm)).elim
      | rw [oppositeLength,length_sq,h,k];unfold sqNorm vsub sqDist;ring
  rw [opposite,dite_eq_left hit,div_pow];exact congrArg (·/upperRadius^2) e

theorem accounts (T : Chart M P hk two p) (d : Deep) :
    let s:=incident p.model d
    (∑t∈s,theta M P hk two p t (deepIndex d))=2*Real.pi ∧
      ∀k : K11.Star.ElevenLow.Key,s.card=K11.Star.ElevenLow.degree k →
      (∑t∈s,areaAt M P hk two p t)≤((K11.Star.ElevenLow.coefficient k:ℝ)/100000)*∑t∈s,opposite M P hk two p t d:=by
  let s:=incident p.model d;let x:=v (deepIndex d)
  have dx : x∈deepSites M.diagram.center:=by dsimp only [x];rw [deep_name];exact low_mem M two _
  have interior:=mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1
  have si : s⊆tiles p.model:=Finset.filter_subset _ _
  have conv (w : M.diagram.Face→ℝ) : (∑t∈s,w (face t))=∑f∈B16.StarFaceGeometry.star M.diagram.center x,w f:=by
    rw [←incident_tiles M P hk two p T d,Finset.sum_image (T.separate.mono si)]
  constructor
  · exact (conv (angleAt x)).trans (all_angles M.diagram.normalizedCover interior (Finset.Subset.refl _))
  intro k degree
  have count : (neighbors M.diagram.center x).card=K11.Star.ElevenLow.degree k:=by
    rw [←star_card M.diagram.normalizedCover interior,←incident_tiles M P hk two p T d,
      Finset.card_image_iff.mpr (T.separate.mono si)];exact degree
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have iso:=DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxStar.physical M.diagram.normalizedCover interior k count upperRadius U
  let opp (f : M.diagram.Face):=if h:x∈f.val then (oppositeLength (⟨f,h⟩:IncidentFace M.diagram.center x)/upperRadius)^2 else 0
  have main : (∑t∈s,areaAt M P hk two p t)=∑f : IncidentFace M.diagram.center x,area f.val upperRadius:=
    (conv (fun f=>area f upperRadius)).trans (Finset.sum_subtype _ (fun f=>mem_star f x) _)
  have cost : (∑t∈s,opposite M P hk two p t d)=(∑f : IncidentFace M.diagram.center x,oppositeLength f^2)/upperRadius^2:=by
    change (∑t∈s,opp (face t))=_
    rw [conv,Finset.sum_subtype (B16.StarFaceGeometry.star M.diagram.center x) (fun f=>mem_star f x) opp,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f _;simp only [opp,dite_eq_left f.property,div_pow]
  rw [main,cost,mul_div_assoc'];exact iso

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
