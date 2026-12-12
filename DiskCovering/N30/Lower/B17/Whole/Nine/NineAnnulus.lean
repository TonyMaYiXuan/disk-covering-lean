module

public import DiskCovering.N30.Lower.B17.K9
public import DiskCovering.N30.Lower.B17.FourDeep.Anchor
public import DiskCovering.N30.Lower.B16.Individual.RimFlux
public import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepExit
public import DiskCovering.N30.Lower.B18.Planar.Run

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.FourDeep (anchorFloor anchor_area)
open B16.StarFaceGeometry B16.TwoFiveStars B15.PositiveCells.ShellFan
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=M.diagram.interiorSites)

def faceCap : ℝ := 12990381057/10^10

private theorem face_cap : maximumArea≤faceCap:=by
  have sq : Real.sqrt 3≤17320508076/10^10:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    norm_num
  unfold maximumArea faceCap
  linarith only [sq]

include full in
/-- The owner and shell polygons each pay the same one-third deficit on
their own original triangulation. Flux is twice the oriented Euclidean area. -/
theorem areas (hm : M.diagram.m=30) (hb : M.diagram.B=17) (sz : P.size=9)
    (S : Classification.OriginalShape.Shape M P) (loss : (1/3:ℝ)<Classification.B17Profile.Outer.SeventeenProfile.coreTax M.diagram) :
    Classification.OwnerAreaBudget.flux M.diagram < 2*M.diagram.rho^2*(41*faceCap-1/3) ∧
    B16.Individual.RimFlux.flux M.diagram P < 2*M.diagram.rho^2*(15*faceCap-1/3) := by
  let D:=M.diagram
  let C:=OneDeep.Nine.core D
  have pos:=Classification.OwnerAreaBudget.positive_radius D
  have mult : 0<2*D.rho^2:=by positivity
  have card : D.faces.card=41:=by have h:=(diagram_faces M.diagram).2;dsimp only [D] at hm hb ⊢;omega
  have lossAll : (1/3:ℝ)<∑ f : D.Face,tax D.rho f:=loss.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      (fun f _ _=>tax_nonneg D.normalizedCover pos f))
  have all:=Classification.OwnerAreaBudget.total_tax_eq D
  rw [card] at all
  have cardQ : (originalBlock M.root).card=13:=by
    rw [full];have h:=owner_partition M.diagram;change M.diagram.B+M.diagram.interiorSites.card=M.diagram.m at h;omega
  have cards:=S.faces
  have cardC : C.card=15:=by
    change (layer D (Q D) 3).card=15
    rw [core_card];dsimp only [D];change (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center M.diagram.interiorSites).card=15
    rw [←full];omega
  have coreloss : (∑ f∈C,tax D.rho f)=15*maximumArea-∑ f∈C,area f D.rho:=by
    simp [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,cardC]
  have layersEq : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces D.center (originalBlock M.root)=C:=by
    ext f
    rw [full]
    exact (by simp [DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces];rfl : f∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces D.center D.interiorSites ↔ f.val⊆Q D).trans
      (OneDeep.Nine.mem_core D f).symm
  have inner : B16.Individual.RimFlux.flux D P=2*D.rho^2*∑ f∈C,area f D.rho:=by
    rw [B16.Individual.RimFlux.flux_eq,layersEq,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun f _=>Classification.OwnerAreaBudget.face_flux_eq D f)
  change (1/3:ℝ)<∑f∈C,tax D.rho f at loss
  rw [Classification.OwnerAreaBudget.flux_eq,inner]
  constructor <;> apply mul_lt_mul_of_pos_left _ mult <;>
    norm_num only [Nat.cast_ofNat] at all <;> linarith only [all,lossAll,loss,coreloss,face_cap]

structure Ring : Prop where
  extent : (∑ i,B18.Planar.B18Actual.RunGeometry.steps M P full i)=17
  bounds : ∀i,1≤B18.Planar.B18Actual.RunGeometry.steps M P full i ∧ B18.Planar.B18Actual.RunGeometry.steps M P full i≤3
  ears : (B18.Planar.B18Actual.RunGeometry.marked M P full).card=Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram
  anchor_area : (anchorFloor:ℝ)≤(1/2)*∑i,cross (M.diagram.boundary.switch i)
    (M.diagram.boundary.switch (M.diagram.boundary.next i))
  area_bounds : Classification.OwnerAreaBudget.flux M.diagram < 2*M.diagram.rho^2*(41*faceCap-1/3) ∧
    B16.Individual.RimFlux.flux M.diagram P < 2*M.diagram.rho^2*(15*faceCap-1/3)

theorem ring (hm : M.diagram.m=30) (hb : M.diagram.B=17) (sz : P.size=9)
    (S : Classification.OriginalShape.Shape M P) (four : (deepSites M.diagram.center).card=4) : Ring M P full := by
  let D:=M.diagram
  obtain ⟨_,_,_,taxed⟩:=DiskCovering.N30.Lower.B17.NineReceivers.low_star M P hm hb sz full S four
  have span:=mixed_span_seventeen D hb hm.le (D.rho_lt.trans radius_lt_upperRadius)
  refine ⟨?_,?_,B18.Planar.B18Actual.RunGeometry.ear_count_of_span M P full span,
    anchor_area D (D.rho_lt.trans radius_lt_upperRadius),areas M P full hm hb sz S taxed⟩
  · simp_rw [B18.Planar.B18Actual.RunGeometry.sum_steps M P full];rw [←hb];exact (runs_of_span M P full span).total
  · intro i
    have pos:=(DiskCovering.N30.Lower.B17.NineReceivers.physical M P hb sz full S.turn i).1
    let j : Fin (width M P full i):=⟨0,pos⟩
    have lower : 1≤jump M P full i j:=by unfold jump;split <;> decide
    refine ⟨?_,Rings.FourStep.steps_le_three M P full hm hb i⟩
    rw [B18.Planar.B18Actual.RunGeometry.sum_steps M P full i]
    exact lower.trans (Finset.single_le_sum (fun k _=>Nat.zero_le (jump M P full i k)) (Finset.mem_univ j))
end
end DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus
