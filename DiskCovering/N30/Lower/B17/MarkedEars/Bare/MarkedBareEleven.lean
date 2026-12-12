module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxExit
meta import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxExit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareEleven
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DeepGeometry.Flux.DeepFlux DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree

def bare (m : Fin 1038) := decide ((innerFaces m).filter (fun t=>deepIndex 0∉t ∧ deepIndex 1∉t)=∅)

private theorem cases_checked : ∀m : Fin 664, let i:=Fin.castLE (show 664≤1038 by decide) m
    bare i=true → (incident i 0).card≤8 → (incident i 1).card≤8 → coverage profiles i true=true := by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm hb whole in
theorem installed (limit : ∀x∈deepSites M.diagram.center,(neighbors M.diagram.center x).card≤8) (p : Placement) (lim : p.model.val<664)
    (place : Placed (g M P hk two) p) (one : ears M.diagram=1) (noCap : bare p.model=true) : False:=by
  let D:=M.diagram
  have T:=chart M P hk two p whole (Whole.Eleven.ElevenCatalog.physical M P hk two hm hb whole) place
  have atDeep (d : Deep) : (incident p.model d).card≤8:=by
    let v:=coord M P hk two p (deepIndex d)
    have deep : v∈deepSites D.center:=by dsimp only [v];rw [deep_name];exact low_mem M two _
    have inside:=mem_interiorSites.mp (Finset.mem_sdiff.mp deep).1
    have b:=limit v deep
    rw [←star_card D.normalizedCover inside,←incident_tiles M P hk two p T d,
      Finset.card_image_iff.mpr (T.separate.mono (show incident p.model d⊆tiles p.model from Finset.filter_subset _ _))] at b
    exact b
  let m : Fin 664:=⟨p.model.val,lim⟩
  have same : Fin.castLE (show 664≤1038 by decide) m=p.model:=Fin.ext rfl
  have paid:=cases_checked m
  change bare _=true → _ → _ → coverage profiles _ true=true at paid
  rw [same] at paid
  exact DeepGeometry.Flux.DeepFlux.physical M P hk two hm hb whole p place true one (paid noCap (atDeep 0) (atDeep 1))

include hk hm hb whole in
/-- A single original ear on an eleven-site shell forces a pure-shell central face,
irrespective of the widths or the position of the ear. -/
theorem original (S : Classification.OriginalShape.Shape M P) (one : ears M.diagram=1)
    (noCap : ∀f∈layer M.diagram (Q M.diagram) 3,∃z∈deepSites M.diagram.center,z∈f.val) : False:=by
  obtain ⟨d,a,p,w,lim,place,_⟩:=Whole.Eleven.ElevenOriginalSource.physical M P hk hm hb whole S
  let C:=rebase P a
  have hkC : C.size=11:=hk
  have T:=chart M C hkC d p whole (Whole.Eleven.ElevenCatalog.physical M C hkC d hm hb whole) place
  let v:=coord M C hkC d p
  let u:=v (deepIndex 0)
  let y:=v (deepIndex 1)
  have at0 : u∈deepSites M.diagram.center:=by dsimp only [u,v];rw [deep_name];exact low_mem M d _
  have at1 : y∈deepSites M.diagram.center:=by dsimp only [y,v];rw [deep_name];exact low_mem M d _
  have ne:u≠y:=by
    dsimp only [u,y,v]
    rw [deep_name,deep_name];exact ((deep M d).injective.comp p.deepEquiv.injective).ne (by decide)
  have duo : deepSites M.diagram.center={u,y}:=by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset at0 (Finset.singleton_subset_iff.mpr at1))
    rw [d,Finset.card_pair ne]
  have bareNow : bare p.model=true:=by
    apply decide_eq_true
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t there
    obtain ⟨inside,nonzero,nonone⟩:=Finset.mem_filter.mp there
    have trueFace : DeepGeometry.Flux.DeepFlux.original M C hkC d p t∈layer M.diagram (Q M.diagram) 3:=
      T.central ▸ Finset.mem_image_of_mem _ inside
    obtain ⟨z,hz,present⟩:=noCap _ trueFace
    simp only [duo,Finset.mem_insert,Finset.mem_singleton] at hz
    rw [T.face _ (Finset.mem_union_left _ inside)] at present
    obtain ⟨i,hi,eq⟩:=Finset.mem_image.mp present
    rcases hz with rfl|rfl
    · exact nonzero ((deep_fiber M C hkC d p 0 i).mp eq ▸ hi)
    · exact nonone ((deep_fiber M C hkC d p 1 i).mp eq ▸ hi)
  have limits:=DeepGeometry.DeepLimits.physical M P hm hb whole S (Or.inr hk)
  have bound (x) (dx:x∈deepSites M.diagram.center) : (neighbors M.diagram.center x).card≤8:=by
    simpa only [hk,ite_true] using limits.one_limit one x dx
  exact installed M C hkC d hm hb whole bound p lim place one bareNow

include hk hm hb whole in
theorem shell_face (S : Classification.OriginalShape.Shape M P) (one : ears M.diagram=1) :
    ∃f∈layer M.diagram (Q M.diagram) 3,Disjoint f.val (deepSites M.diagram.center):=by
  classical
  by_contra! absent
  apply original M P hk hm hb whole S one
  intro f hf
  have meets:=Finset.not_disjoint_iff.mp (absent f hf)
  obtain ⟨v,inside,deep⟩:=meets
  exact ⟨v,deep,inside⟩

end
end DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareEleven
