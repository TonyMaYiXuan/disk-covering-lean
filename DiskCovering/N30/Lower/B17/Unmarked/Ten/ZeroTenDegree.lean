module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowMount
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree
open Whole.Ten.TenGraph Whole.Ten.TenContours Rings.RingMesh Rings.RingRows
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Fin.NatCast

def occurs (ts : Finset (Finset (Fin 13))) (x y : Fin 13) : Prop :=
  x≠y ∧ ∃t∈ts,x∈t ∧ y∈t
instance (ts : Finset (Finset (Fin 13))) (x y : Fin 13) : Decidable (occurs ts x y):=by unfold occurs;infer_instance

def incidence (ts : Finset (Finset (Fin 13))) (x : Fin 13) :=
  (Finset.univ.filter (fun y=>occurs ts x y)).card

def degree (m : Fin 1976) (w : Code 10) (x : Fin 13) :=
  incidence (Whole.Ten.TenLowMount.source m) x+(if x.val<10 then Rings.RingMesh.advance w (x.val:Fin 10)+1 else 0)

def valid (m : Fin 1976) (w : Code 10) : Prop:=
  (∀j : Rim,4≤degree m w (shellLabel j)) ∧ (∃i : Fin 13,degree m w i≤5) ∧
    ∀i j : Rim,occurs (Whole.Ten.TenLowMount.source m) (shellLabel i) (shellLabel j) →
      ¬(degree m w (shellLabel i)=4 ∧ degree m w (shellLabel j)=4)
instance (m : Fin 1976) (w : Code 10) : Decidable (valid m w):=by unfold valid;infer_instance

private theorem frames : ∀p : Frame,Function.Bijective (Whole.Ten.TenLowMount.cell p) ∧
    (∀j : Rim,Whole.Ten.TenLowMount.cell p (shellLabel j)=.inl ((Whole.Ten.TenLowMount.motion p).site j)) ∧
    (∀u : Fin 13,10≤u.val→∃j : Deep,Whole.Ten.TenLowMount.cell p u=.inr j):=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
variable {m : Fin 1976} {p : Frame} {w : Code 10} (A : Whole.Ten.TenLowMount.Installation M P hk three hb whole m p w)
local notation "nm" => Whole.Ten.TenLowMount.name M P hk three p
local notation "ts" => Whole.Ten.TenLowMount.source m

include A in
theorem sides (x y : Fin 13) : occurs ts x y ↔ VoronoiAdjacent M.diagram.center (nm x) (nm y):=by
  have inj:Function.Injective nm:=(Whole.Ten.TenGraph.distinct M P hk three).comp (frames p).1.injective
  have located (j : Fin 13) : nm j∈originalBlock M.root:=whole.symm ▸ Whole.Ten.TenGraph.owned M P hk three _
  constructor
  · rintro ⟨ne,t,mem,atX,atY⟩
    have h: t.image nm∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D):=A.centerFaces ▸ Finset.mem_image_of_mem (Finset.image nm) mem
    let f:M.diagram.Face:=⟨_,(Finset.mem_filter.mp h).1⟩
    exact Classification.ShortCaps.original_pair D (f:=f) (inj.ne ne) (Finset.mem_image_of_mem nm atX) (Finset.mem_image_of_mem nm atY)
  · intro edge
    obtain ⟨f,hx,hy,inside⟩:=Classification.TwoFanSatellite.original_edge_has_face_via_filling M.diagram.normalizedCover M.root M.deep
      (Classification.TwoFanSatellite.fills M) (by have h:=M.block_size;omega) (located x) (located y) edge
    have mem : f.val∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D):=Finset.mem_filter.mpr ⟨f.property,whole ▸ inside⟩
    obtain ⟨t,tm,eq⟩:=Finset.mem_image.mp (A.centerFaces.symm ▸ mem)
    have take (u : Fin 13) (atU : nm u∈f.val) : u∈t:=by
      obtain ⟨v,vm,iv⟩:=Finset.mem_image.mp (eq.symm ▸ atU)
      exact inj iv ▸ vm
    exact ⟨fun same=>edge.1 (congrArg nm same),t,tm,take x hx,take y hy⟩

include hm A in
theorem inside_degree (x : Fin 13) :
    incidence ts x=(placed m p).inner (Whole.Ten.TenLowMount.cell p x):=by
  have bij:=(frames p).1
  let c:=Whole.Ten.TenLowMount.cell p
  have img : (Finset.univ.filter (fun y=>occurs ts x y)).image c=
      Finset.univ.filter (fun y=>(placed m p).adj (c x) y=true):=by
    ext y
    obtain ⟨u,rfl⟩:=bij.surjective y
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,A.graph,
      physical_edges M P hk three hm hb whole]
    constructor
    · rintro ⟨v,hit,eq⟩
      have e:=bij.injective eq
      exact e ▸ (sides M P hk three hb whole A x v).mp hit
    · intro edge
      exact ⟨u,(sides M P hk three hb whole A x u).mpr edge,rfl⟩
  rw [incidence,←Finset.card_image_of_injective _ bij.injective,img,Whole.Ten.TenGraph.Graph.inner]

include hm A in
theorem degree_eq (none : ears D=0) (u : Fin 13) : degree m w u=(neighbors M.diagram.center (nm u)).card:=by
  have flag:=A.word.flag
  have un:w.ear=Option.none:=by cases e:w.ear <;> simp_all
  rw [degree,inside_degree M P hk three hm hb whole A]
  by_cases shallow:u.val<10
  · let j:Rim:=⟨u.val,shallow⟩
    have eq:shellLabel j=u:=Fin.ext (Nat.mod_eq_of_lt u.isLt)
    rw [←eq,(frames p).2.1]
    have hcast : (u.val : Fin 10) = ⟨u.val, shallow⟩ := Fin.ext (Nat.mod_eq_of_lt shallow)
    simpa only [widthAt,fee,un,Nat.sub_zero,shellLabel,Fin.val_natCast,Nat.mod_eq_of_lt u.isLt,j,
      shallow,ite_true,Fin.cast_val_eq_self,add_assoc,hcast] using A.rimDegree j
  · obtain ⟨j,atJ⟩:=(frames p).2.2 u (Nat.le_of_not_lt shallow)
    rw [ite_eq_right shallow,add_zero,atJ]
    simpa only [Whole.Ten.TenLowMount.name,Function.comp_apply,atJ,Whole.Ten.TenGraph.label,Sum.elim_inr] using A.degree j

include hm A in
theorem physical (none : ears D=0) : valid m w:=by
  have real:=degree_eq M P hk three hm hb whole A none
  have inside (u : Fin 13) : nm u∈Q D:=Whole.Ten.TenGraph.owned M P hk three _
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [real]
    exact interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _
      (mem_interiorSites.mp (inside _))
  · obtain ⟨v,vm,low⟩:=A.low
    have labels:=Whole.Ten.TenGraph.all_sites M P hk three hm hb
    obtain ⟨x,_,xv⟩:=Finset.mem_image.mp (labels.symm ▸ vm)
    obtain ⟨j,hit⟩:=(frames p).1.surjective x
    exact ⟨j,by rw [real];change (neighbors M.diagram.center (Whole.Ten.TenGraph.label M P hk three (Whole.Ten.TenLowMount.cell p j))).card≤5;rw [hit,xv];exact low⟩
  · rintro i j e ⟨qi,qj⟩
    rw [real] at qi qj
    exact Classification.Quadrilateral.no_adjacent_four M (inside _) (inside _) qi qj ((sides M P hk three hb whole A _ _).mp e)

end
end DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree
