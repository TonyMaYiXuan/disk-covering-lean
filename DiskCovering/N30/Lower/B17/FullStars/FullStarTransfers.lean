module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarTriangle

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarSides
open DeepGeometry.Flux.DeepFlux DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators Classical

/-- A triangle registers a shared side at precisely its opposite vertex. -/
private theorem unique_corner (t s:Tile) (h:t.card=3) (count:(t∩s).card=2) :
    ∃u∈t,∀i∈t,t.erase i=t∩s↔i=u:=by
  have size:(t\(t∩s)).card=1:=by rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,h,count]
  obtain ⟨u,eu⟩:=Finset.card_eq_one.mp size
  have hu:u∈t\(t∩s):=by rw [eu];exact Finset.mem_singleton_self _
  obtain ⟨ut,un⟩:=Finset.mem_sdiff.mp hu
  refine ⟨u,ut,fun i it=>?_⟩
  constructor
  · intro eq
    have no:i∉t∩s:=eq ▸ Finset.notMem_erase i t
    exact Finset.mem_singleton.mp (eu ▸ Finset.mem_sdiff.mpr ⟨it,no⟩)
  · rintro rfl
    ext a
    constructor
    · intro member
      obtain ⟨ne,atT⟩:=Finset.mem_erase.mp member
      by_contra off
      exact ne (Finset.mem_singleton.mp (eu ▸ Finset.mem_sdiff.mpr ⟨atT,off⟩))
    · intro hit
      exact Finset.mem_erase.mpr ⟨fun eq=>un (eq ▸ hit),Finset.inter_subset_left hit⟩

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Whole.Eleven.ElevenCatalog.Placement)

theorem local_transfer (r:Rate) (t:Tile) (h:t.card=3):
    (∑i∈t,(unitCoefficient r p.model t i:ℝ)/100000*value M P hk two p (t.erase i))=
      ∑s∈tiles p.model,sideTransfer M P hk two p r t s:=by
  unfold unitCoefficient
  simp only [Int.cast_sum,Finset.sum_div,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases n:(t∩s).card=2
  · obtain ⟨u,ut,only⟩:=unique_corner t s h n
    rw [Finset.sum_eq_single u]
    · rw [ite_eq_left ((only u ut).mpr rfl),(only u ut).mpr rfl];rfl
    · intro b hb ne
      have miss:t.erase b≠t∩s:=fun eq=>ne ((only b hb).mp eq)
      simp [miss]
    · exact fun no=>(no ut).elim
  · have z:coefficient r t s=0:=by simp [coefficient,half,n,Finset.inter_comm s t]
    simp only [z,ite_self,Int.cast_zero,zero_div,zero_mul,Finset.sum_const_zero,sideTransfer]

theorem all_transfer (r:Rate) (T:Chart M P hk two p):
    (∑t∈tiles p.model,∑i∈t,(unitCoefficient r p.model t i:ℝ)/100000*value M P hk two p (t.erase i))=0:=by
  rw [←balanced M P hk two p r]
  apply Finset.sum_congr rfl
  intro t member
  apply local_transfer M P hk two p r t
  have count:((original M P hk two p t).val).card=3:=(original M P hk two p t).card
  rw [T.face t member,Finset.card_image_of_injOn (T.distinct t member)] at count
  exact count

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarSides
