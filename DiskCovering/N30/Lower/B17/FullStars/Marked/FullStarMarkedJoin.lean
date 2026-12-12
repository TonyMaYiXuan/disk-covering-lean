module

public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPort
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarInterior

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedJoin
open DiskCovering.N30.Lower.B17.FullStars.FullStarInterior DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger DiskCovering.N30.Lower.B17.FullStars.FullStarSides DeepGeometry.Flux.DeepFlux DiskCovering.N30.Lower.B17.FullStars.FullStarModel
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical BigOperators Fin.NatCast

private theorem roles: ∀j:Rim,
    shellIndex j≠shellIndex (j+1) ∧ shellIndex j≠outerIndex j ∧ shellIndex (j+1)≠outerIndex j ∧
    (shellIndex j).val<11 ∧ (shellIndex (j+1)).val<11 ∧ ¬(outerIndex j).val<11 ∧
    ((shellIndex j).val:Rim)=j ∧ ((shellIndex (j+1)).val:Rim)=j+1 ∧ kind (cap j)=4 ∧
    (cap j).erase (shellIndex j)={shellIndex (j+1),outerIndex j} ∧
    (cap j).erase (shellIndex (j+1))={shellIndex j,outerIndex j}:=by decide +kernel

private theorem active (w:Code) (j:Rim):
    (leg w (cap j) (shellIndex j) ↔ 0<widthAt w (j+1)) ∧
    (leg w (cap j) (shellIndex (j+1)) ↔ 0<widthAt w j) ∧
    ¬leg w (cap j) (outerIndex j):=by
  obtain ⟨a,b,c,x,y,z,e,f,k,_⟩:=roles j
  simp only [leg,k,true_and]
  simp [x,y,z,cap,e,f,a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
local notation "D" => M.diagram
local notation "d" => DeepGeometry.Flux.DeepFlux.dist M P hk two p
local notation "B" => DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.interfaceCost M P hk two p

/-- The two square-price legs in a collar triangle belong to its two actual incident shells.
Their owner is the same physical support for that collar edge. -/
theorem collar (T:Chart M P hk two p) (w:Code) (j:Rim):
    B marked w (cap j)=
      (if 0<widthAt w j then (marked.interface/100000:ℝ)*d (shellIndex j) (outerIndex j) else 0)+
      (if 0<widthAt w (j+1) then (marked.interface/100000:ℝ)*d (shellIndex (j+1)) (outerIndex j) else 0):=by
  obtain ⟨a,b,c,_,_,_,_,_,_,e,f⟩:=roles j
  obtain ⟨al,ar,no⟩:=active w j
  have inT:cap j∈tiles p.model:=Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have left:=DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.erase_side M P hk two p T (cap j) inT (shellIndex j) (by simp [cap])
  have right:=DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.erase_side M P hk two p T (cap j) inT (shellIndex (j+1)) (by simp [cap])
  rw [e,DiskCovering.N30.Lower.B17.FullStars.FullStarSides.two_sites M P hk two p _ _ c] at left
  rw [f,DiskCovering.N30.Lower.B17.FullStars.FullStarSides.two_sites M P hk two p _ _ b] at right
  simp only [interfaceCost,cap,Finset.sum_insert (show shellIndex j∉{shellIndex (j+1),outerIndex j} by simp [a,b]),
    Finset.sum_insert (show shellIndex (j+1)∉{outerIndex j} by simp [c]),Finset.sum_singleton]
  change (if leg w (cap j) (shellIndex j) then (marked.interface/100000:ℝ)*square M P hk two p (shellIndex j) (cap j) else 0)+
    ((if leg w (cap j) (shellIndex (j+1)) then (marked.interface/100000:ℝ)*square M P hk two p (shellIndex (j+1)) (cap j) else 0)+
    (if leg w (cap j) (outerIndex j) then _ else 0))=_
  simp only [ite_eq_right no,add_zero,al,ar,left,right]
  rw [add_comm]

private theorem no_core (T:Chart M P hk two p) (w:Code) (t:Tile) (member:t∈innerFaces p.model):
    B marked w t=0:=by
  have inner (z:Site) (on:z∈t):z.val<13:=by
    obtain ⟨g,_,rfl⟩:=Finset.mem_image.mp member
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp on
    exact (by decide +kernel : ∀i:Vertex,(innerIndex i).val<13) j
  have three:t.card=3:=by
    have mem:t∈tiles p.model:=Finset.mem_union_left _ member
    have h:=(DeepGeometry.Flux.DeepFlux.original M P hk two p t).card
    rw [T.face t mem,Finset.card_image_of_injOn (T.distinct t mem)] at h
    exact h
  have outside:¬∃z∈t,13≤z.val:=fun ⟨z,h,large⟩=>Nat.not_le.mpr (inner z h) large
  have count:((t.filter (fun i=>11 ≤ i.val)).card)≤3:=
    by rw [←three];exact Finset.card_le_card (Finset.filter_subset _ _)
  have kind':kind t≠4:=by rw [kind,ite_eq_right outside];omega
  simp [interfaceCost,DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.leg,kind']

theorem total (T:Chart M P hk two p) (w:Code):
    (∑t∈tiles p.model,B marked w t)=
    ∑j:Rim,if 0<widthAt w j then (marked.interface/100000:ℝ)*
      (d (shellIndex j) (outerIndex (j-1))+d (shellIndex j) (outerIndex j)) else 0:=by
  let A (j:Rim):ℝ:=if 0<widthAt w j then (marked.interface/100000:ℝ)*d (shellIndex j) (outerIndex j) else 0
  let Z (j:Rim):ℝ:=if 0<widthAt w j then (marked.interface/100000:ℝ)*d (shellIndex j) (outerIndex (j-1)) else 0
  have cancel (j:Rim):j+1-1=j:=by abel
  have paid (j:Rim):B marked w (cap j)=A j+Z (j+1):=by simp only [A,Z,cancel,collar M P hk two p T]
  have closed:(∑j:Rim,Z (j+1))=∑j:Rim,Z j:=Equiv.sum_comp (Equiv.addRight (1:Rim)) Z
  rw [tiles,Finset.sum_union (DeepGeometry.Flux.DeepFlux.separate _),Finset.sum_eq_zero (fun t h=>no_core M P hk two p T w t h),
    zero_add,collarFaces,Finset.sum_image (by
      exact (by decide +kernel : Function.Injective cap).injOn),Finset.sum_congr rfl (fun j _=>paid j),
    Finset.sum_add_distrib,closed,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases pos:0<widthAt w j <;> simp only [A,Z,pos,ite_true,ite_false,add_zero,mul_add]; ring

end
end DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedJoin
