module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarInterior
open DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarTriangle DiskCovering.N30.Lower.B17.FullStars.FullStarSides DiskCovering.N30.Lower.B17.FullStars.FullStarModel DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Whole.Eleven.ElevenGraph
open scoped BigOperators Classical Fin.NatCast

def leg (w:Code) (t:Tile) (i:Site):Prop:=
  kind t=4 ∧ i.val<11 ∧ ∃j∈t,j≠i ∧ j.val<11 ∧ 0<widthAt w (j.val:Rim)
instance (w:Code) (t:Tile) (i:Site):Decidable (leg w t i):=by unfold leg;infer_instance

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
local notation "D" => M.diagram
local notation "face" => original M P hk two p

theorem erase_side (T:Chart M P hk two p) (t:Tile) (ht:t∈tiles p.model) (i:Site) (mem:i∈t):
    DeepGeometry.Flux.DeepFlux.square M P hk two p i t=DiskCovering.N30.Lower.B17.FullStars.FullStarSides.value M P hk two p (t.erase i):=by
  have size:t.card=3:=by
    have s:=(face t).card
    rw [T.face t ht,Finset.card_image_of_injOn (T.distinct t ht)] at s;exact s
  obtain ⟨j,k,ne,E⟩:=Finset.card_eq_two.mp (show (t.erase i).card=2 by rw [Finset.card_erase_of_mem mem,size])
  have jmem:j∈t.erase i:=E ▸ (by simp)
  have kmem:k∈t.erase i:=E ▸ (by simp)
  have eq:t={i,j,k}:=by rw [←E,Finset.insert_erase mem]
  rw [DeepGeometry.Flux.DeepFlux.named_square M P hk two p T t ht i j k eq (Finset.mem_erase.mp jmem).1.symm
    (Finset.mem_erase.mp kmem).1.symm ne,E,DiskCovering.N30.Lower.B17.FullStars.FullStarSides.two_sites M P hk two p j k ne]

def interfaceCost (r:Rate) (w:Code) (t:Tile):ℝ:=∑i∈t,if leg w t i then
  (r.interface/100000:ℝ)*DeepGeometry.Flux.DeepFlux.square M P hk two p i t else 0

theorem decomposition (T:Chart M P hk two p) (r:Rate) (w:Code) (t:Tile) (ht:t∈tiles p.model):
    charge M P hk two p r w t=bill M P hk two p r w (face t)+
    (∑i∈t,(unitCoefficient r p.model t i/100000:ℝ)*DiskCovering.N30.Lower.B17.FullStars.FullStarSides.value M P hk two p (t.erase i))-
      interfaceCost M P hk two p r w t:=by
  rw [←base_bill M P hk two p T r w t ht]
  have one (i:Site) (hi:i∈t):
      (edgeFee r p.model w t i/100000:ℝ)*DeepGeometry.Flux.DeepFlux.square M P hk two p i t=
      (side r p.model w i/100000:ℝ)*DeepGeometry.Flux.DeepFlux.square M P hk two p i t+
      (unitCoefficient r p.model t i/100000:ℝ)*DiskCovering.N30.Lower.B17.FullStars.FullStarSides.value M P hk two p (t.erase i)-
      (if leg w t i then (r.interface/100000:ℝ)*DeepGeometry.Flux.DeepFlux.square M P hk two p i t else 0):=by
    rw [←erase_side M P hk two p T t ht i hi]
    by_cases test:leg w t i <;> simp only [leg] at test ⊢ <;> simp [edgeFee,test] <;> ring
  unfold charge DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger.base interfaceCost
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl one,Finset.sum_sub_distrib,Finset.sum_add_distrib];ring

def joint:Finset M.diagram.Face:=layer D (Q D) 3∪layer D (Q D) 2

theorem accounted (T:Chart M P hk two p) (r:Rate) (w:Code):
    (∑f∈joint M,bill M P hk two p r w f)=
      (∑t∈tiles p.model,charge M P hk two p r w t)+∑t∈tiles p.model,interfaceCost M P hk two p r w t:=by
  have originalTiles:(tiles p.model).image face=joint M:=by
    rw [tiles,Finset.image_union,T.central,T.collar];rfl
  rw [←originalTiles,Finset.sum_image T.separate]
  rw [Finset.sum_congr rfl (decomposition M P hk two p T r w),Finset.sum_sub_distrib,Finset.sum_add_distrib,
    DiskCovering.N30.Lower.B17.FullStars.FullStarSides.all_transfer M P hk two p r T];ring

/-- Each triangle price is indexed independently. Only the two exterior-facing legs of a marked
shell can leave a transfer in the displayed right hand side. -/
theorem inner_upper (T:Chart M P hk two p) (r:Rate) (w:Code) (money:Tile→ℤ)
    (bind:∀t∈tiles p.model,DiskCovering.N30.Lower.B17.FullStars.FullStarLookup.price r p.model w t=some (money t)):
    (∑f∈joint M,bill M P hk two p r w f)≤
      ((∑t∈tiles p.model,money t:ℤ):ℝ)/Faces.FullFaceGrid.den+∑t∈tiles p.model,interfaceCost M P hk two p r w t:=by
  rw [accounted M P hk two p T r w,Int.cast_sum,Finset.sum_div]
  exact add_le_add (Finset.sum_le_sum (fun t h=>DiskCovering.N30.Lower.B17.FullStars.FullStarLookup.paid M P hk two p T r w t h _ (bind t h))) le_rfl

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarInterior
