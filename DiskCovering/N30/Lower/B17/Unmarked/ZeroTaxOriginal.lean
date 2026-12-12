module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowMount
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical Rings.RingMesh
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Fin.NatCast

def decode (i : Fin 13) : Whole.Eleven.ElevenGraph.Vertex :=
  if h:i.val<11 then .inl ⟨i.val,h⟩ else .inr ⟨i.val-11,by have hi:=i.isLt;omega⟩

private theorem decode_laws :
    Function.Injective decode ∧ (∀v : Whole.Eleven.ElevenGraph.Vertex,index v<13 ∧ decode (index v:Fin 13)=v) ∧
      (∀j : Fin 11,decode (j.val:Fin 13)=.inl j):=by native_decide

private theorem ten_injective : ∀p : Whole.Ten.TenContours.Frame,Function.Injective (Whole.Ten.TenLowMount.cell p):=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include whole in
private theorem pays_image {V : Type*} [DecidableEq V] (cells : Finset (Finset V))
    (id : V→ℕ) (orig : V→Fin M.diagram.m) (f : Fin 13→Fin M.diagram.m)
    (cancel : ∀v, f (id v:Fin 13)=orig v)
    (installed : cells.image (Finset.image orig)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D)) :
    ∀s∈cells.image (Finset.image id),∃z∈DiskCovering.N30.Lower.B17.Leaf.core M,z.val=s.image (fun j : ℕ => f (j:Fin 13)):=by
  rintro _ mem
  obtain ⟨a,am,rfl⟩:=Finset.mem_image.mp mem
  have raw:=Finset.mem_filter.mp (installed ▸ Finset.mem_image_of_mem (Finset.image orig) am)
  let z:M.diagram.Face:=⟨a.image orig,raw.1⟩
  have inside:z.val⊆originalBlock M.root:=whole.symm ▸ raw.2
  refine ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩,?_⟩
  rw [Finset.image_image]
  exact Finset.image_congr (fun j _=>(cancel j).symm)

theorem ten_network (hk : P.size=10) (three : (deepSites M.diagram.center).card=3)
    {hb : M.diagram.B=17} {m : Fin 1976} {p : Whole.Ten.TenContours.Frame} {w : Code 10}
    (A : Whole.Ten.TenLowMount.Installation M P hk three hb whole m p w) :
    Network M P hk (Whole.Ten.TenLowMount.motion p) (ten m) (Whole.Ten.TenLowMount.name M P hk three p):=by
  constructor
  · exact (Whole.Ten.TenGraph.distinct M P hk three).comp (ten_injective p)
  · exact fun j=>whole.symm ▸ Whole.Ten.TenGraph.owned M P hk three (Whole.Ten.TenLowMount.cell p j)
  · exact Whole.Ten.TenLowMount.shellName M P hk three p
  · intro s sm v vm
    obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp sm
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp vm
    exact j.isLt
  · apply pays_image M whole _ Fin.val _ _ _ A.centerFaces
    intro v;congr 1;exact Fin.ext (Nat.mod_eq_of_lt v.isLt)

def motion (p : Whole.Eleven.ElevenCatalog.Placement) : Motion 11:=⟨p.start,p.back⟩

include whole in
theorem eleven_network (hk : P.size=11) (two : (deepSites M.diagram.center).card=2)
    (hm : M.diagram.m=30) (hb : M.diagram.B=17) (p : Whole.Eleven.ElevenCatalog.Placement) (lim : p.model.val<664)
    (placed : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p) :
    Network M P hk (motion p) (eleven ⟨p.model.val,lim⟩) (Whole.Eleven.ElevenCatalog.name M P hk two p ∘ decode):=by
  have central:=Whole.Eleven.ElevenCatalog.true_complex M P hk two (Whole.Eleven.ElevenCatalog.physical M P hk two hm hb whole) p placed
  constructor
  · exact ((Whole.Eleven.ElevenGraph.distinct M P hk two).comp p.vertices.injective).comp decode_laws.1
  · exact fun j=>whole.symm ▸ Whole.Eleven.ElevenGraph.owned M P hk two (p.vertices (decode j))
  · intro j
    simp only [Function.comp_apply,decode_laws.2.2 j]
    change Whole.Eleven.ElevenGraph.shell M P hk (p.rimEquiv j)=P.vertex (receiver hk (motion p) j)
    rw [Whole.Eleven.ElevenCatalog.site_equiv];rfl
  · intro s sm v vm
    obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp sm
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp vm
    exact (decode_laws.2.1 j).1
  · apply pays_image M whole _ index _ _ _ central
    exact fun v=>congrArg (Whole.Eleven.ElevenCatalog.name M P hk two p) (decode_laws.2.1 v).2

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal
