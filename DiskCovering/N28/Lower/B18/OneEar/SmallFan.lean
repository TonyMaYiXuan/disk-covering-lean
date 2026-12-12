module

public import DiskCovering.N28.Lower.B18.OneEar.ExteriorBudget

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Budget
open Root (upperRadius upperRadiusQ)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Minimality.FiveStar Minimality.OwnerEdgeTax Minimality.TwoSideCapacity
open Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

include T in
theorem degree (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius)
    (h9 : A.rim.size=9) (hd : (deepSites d).card=1) : (neighbors d A.root.val).card≤7 :=by
  have deep : A.root.val∈deepSites d :=Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
  have cost:=residual T h18 one hn deep
  have cap : (neighbors d A.root.val).card≤9 :=by
    rw [←SingleDeep.Links.actual_neighbors A h9 hd]
    have h:=(Finset.card_image_le (s:=(Finset.univ.filter (fun j=>SingleDeep.Links.flags A h9 j=true))) (f:=SingleDeep.Links.site A h9))
    exact h.trans (by simpa using (Finset.card_filter_le (s:=Finset.univ) (fun j=>SingleDeep.Links.flags A h9 j=true)))
  by_contra! large
  rcases show (neighbors d A.root.val).card=8 ∨ (neighbors d A.root.val).card=9 by omega with eight|nine
  · have low:=Geometry.UnitDiskVoronoi.VoronoiStarArea.eight_le_loss hn (mem_interiorSites.mp A.root.property) eight.ge
    have ur : upperRadius≠0:=by norm_num [upperRadius,upperRadiusQ]
    have x:=mul_le_mul_of_nonneg_left low (sq_nonneg upperRadius⁻¹)
    have term (f : IncidentFace d A.root.val) :
        upperRadius⁻¹^2*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2-Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val)=Minimality.OwnerEdgeTax.A-value f.val :=by
      dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.A,Geometry.UnitDiskVoronoi.VoronoiStarArea.area,Minimality.OwnerEdgeTax.A,value,area2]
      field_simp [ur]
    rw [Finset.mul_sum] at x
    simp_rw [term] at x
    have eq : upperRadius⁻¹^2*((7354/10000:ℝ)*upperRadius^2)=7354/10000 :=by field_simp [ur]
    change upperRadius⁻¹^2*((7354/10000:ℝ)*upperRadius^2)≤_ at x
    linarith only [x,cost,eq]
  · linarith only [cost,DiskCovering.N28.Lower.B18.DeepBudget.nine_loss hn deep nine]

theorem long_original (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1) (h9 : A.rim.size=9)
    (hd : (deepSites d).card=1) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    ∃ i,4≤T.advances i :=by
  by_contra! short
  exact DiskCovering.N28.Lower.B18.OneEar.Actual.excluded A h18 h9 hd one hu hn T (fun i=>by have:=short i; omega)
    (degree T h18 one hn h9 hd)
end
end DiskCovering.N28.Lower.B18.OneEar.Budget
