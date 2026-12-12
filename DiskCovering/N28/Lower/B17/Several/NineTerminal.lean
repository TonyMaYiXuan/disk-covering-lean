module

public import DiskCovering.N28.Lower.B17.Several.NineRows
public import DiskCovering.N28.Lower.B17.Several.NinePayments
meta import DiskCovering.N28.Lower.B17.Several.NineRows
meta import DiskCovering.N28.Lower.B17.Several.NinePayments

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Nine
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

/-- The barycentric cells cover the closed affine carrier even when the origin lies
on a side. Each cell uses its own equation for the two original deep centers. -/
theorem port_bound (M : Model A) (F : Origin M) (hn : NormalizedCover d upperRadius) :
    (B16.LowDegree.DeepPayment.outerArea A+∑ i,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace i))≤
      (20*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-(portPrice M.body:ℝ))*upperRadius^2 :=by
  by_contra! bad
  have cover:=Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp all_ports M.body (by simpa using M.inventory))
  obtain ⟨i,hi,same,near,located⟩:=chosen portCatalogue M F hn cover
  obtain ⟨r,gram,shape⟩:=priced_port i hi
  exact reject M F hn (portPrice i.spec.body) i.spec r gram shape same near located (by simpa only [same] using bad)

/-- At the one-ear budget 45 of the 56 two-deep port types already
contradict their twenty original face areas. Only the eleven cheaper bodies
require the marked-annulus comparison. -/
def singleRemainder := portBodies.toList.filter fun b=>decide (portPrice b<36/25)
theorem singleRemainder_count : singleRemainder.length=11 :=by native_decide

theorem single_reduction (h17 : C.count=17) (h9 : A.rim.size=9) (Q : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E) (one : Fintype.card (OwnerFace d)=1)
    (small : ∀ M : Model A,M.body∈singleRemainder → False) : False :=by
  obtain ⟨M⟩:=single_model h17 h9 Q hu hn hp T one
  by_cases low : portPrice M.body<36/25
  · exact small M (List.mem_filter.mpr ⟨M.inventory,decide_eq_true low⟩)
  obtain ⟨F⟩:=origin M Q hu hn hp
  have paid:=port_bound M F hn
  have actual:=DiskCovering.N28.Lower.B17.OneEar.twenty T h17 one hn
  have cost : (36/25:ℝ)≤(portPrice M.body:ℝ):=by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 (le_of_not_gt low)
  nlinarith only [paid,actual,mul_le_mul_of_nonneg_right cost (sq_nonneg upperRadius)]

theorem no_nine (h17 : C.count=17) (h9 : A.rim.size=9) (Q : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (many : 2≤Fintype.card (OwnerFace d)):False:=by
  obtain ⟨M,inCore⟩:=model (A:=A) h17 h9 Q hu hn hp many
  obtain ⟨F⟩:=origin M Q hu hn hp
  have funds:=twenty_strong (A:=A) h17 Q hn many
  -- For equal catalogue widths use the body-specific port floor. Otherwise
  -- the direct two-ear catalogue covers this body with fewer closed cells.
  by_cases enough : (portItems.filter (fun i=>i.spec.body==M.body)).length≤
      (items.filter (fun i=>i.spec.body==M.body)).length ∧ 47/100≤portPrice M.body
  · have price:=port_bound M F hn
    have d : (47/100:ℝ)≤(portPrice M.body:ℝ):=by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 enough.2
    nlinarith only [funds,price,mul_le_mul_of_nonneg_right d (sq_nonneg upperRadius)]
  have cover:=Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp all_core M.body (by simpa using inCore))
  obtain ⟨i,hi,same,near,located⟩:=chosen coreCatalogue M F hn cover
  obtain ⟨r,gram,shape,_⟩:=genuine i hi
  exact reject M F hn (47/100) i.spec r gram shape same near located (by simpa only [Rat.cast_div, Rat.cast_ofNat] using funds)
end
end DiskCovering.N28.Lower.B17.Several.Nine
