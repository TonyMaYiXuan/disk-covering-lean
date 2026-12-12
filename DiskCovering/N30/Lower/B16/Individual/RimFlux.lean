module

public import DiskCovering.N30.Lower.B16.Individual.PhysicalFluxes
public import DiskCovering.N30.Lower.B15.PhysicalFaceCap
public import DiskCovering.N30.Lower.Classification.PhysicalRim

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual.RimFlux
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def flux {Q : Finset (Fin D.m)} (P : Data D.center Q) : ℝ :=
  ∑ i, cross (D.center (P.vertex i)) (D.center (P.vertex (finRotate P.size i)))

def rowDeficit (f : D.Face) : ℝ :=
  2*(triangleCap:ℝ)*D.rho^2 - ∑ e ∈ directedEdges (positiveTriangle f),edgeFlux D e

theorem deficit_nonneg (f : D.Face) : 0 ≤ rowDeficit D f := sub_nonneg.mpr (face_flux D f)

theorem flux_eq {Q : Finset (Fin D.m)} (P : Data D.center Q) :
    flux D P = ∑ f ∈ faces D.center Q,∑ e ∈ directedEdges (positiveTriangle f),edgeFlux D e := by
  have h := sum_faces_eq_boundary (faces D.center Q) (fun f => directedEdges (positiveTriangle f))
    (edgeFlux D) (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [edgeFlux,cross]; ring)
  change _ = ∑ e ∈ rim D.center Q,edgeFlux D e at h
  rw [P.rim_complete,Finset.sum_image] at h
  · exact h.symm
  · intro i _ j _ he
    exact P.vertex.injective (congrArg Prod.fst he)

theorem count_eq (Q : Finset (Fin D.m)) :
    (faces D.center Q).card=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card := by
  have he : (faces D.center Q).image Subtype.val=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q := by
    ext v
    constructor
    · intro hv
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp hf).2⟩
    · intro hv
      obtain ⟨hf,hsub⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_image.mpr ⟨⟨v,hf⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsub⟩,rfl⟩
  rw [←he,Finset.card_image_of_injective _ Subtype.val_injective]

theorem settled {Q : Finset (Fin D.m)} (P : Data D.center Q) :
    flux D P + ∑ f∈faces D.center Q,rowDeficit D f =
      ((DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card:ℝ)*(2*(triangleCap:ℝ)*D.rho^2) := by
  have rowDeficit_sum : (∑ f∈faces D.center Q,rowDeficit D f) =
    ((DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card:ℝ)*(2*(triangleCap:ℝ)*D.rho^2) -
      ∑ f∈faces D.center Q,∑ e∈directedEdges (positiveTriangle f),edgeFlux D e := by
    simp only [rowDeficit,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,count_eq]
  rw [flux_eq D P,rowDeficit_sum]
  ring

/-- Every debit refers to this subset of the actual faces of the original block.
Zero debit takes the empty subset regardless of the shape of the block. -/
def Pays (Q : Finset (Fin D.m)) (debit : ℕ) : Prop :=
  ∃ F ⊆ faces D.center Q, 2*D.rho^2*((debit:ℝ)/1000) ≤ ∑ f∈F,rowDeficit D f

theorem pays_zero (Q : Finset (Fin D.m)) : Pays D Q 0 := ⟨∅,Finset.empty_subset _,by simp⟩

theorem budget {Q : Finset (Fin D.m)} (P : Data D.center Q) {debit : ℕ}
    (hcount : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card+P.size≤26) (pay : Pays D Q debit) :
    flux D P ≤ 2*D.rho^2*((26-(P.size:ℝ))*(triangleCap:ℝ)-(debit:ℝ)/1000) := by
  obtain ⟨F,hF,paid⟩ := pay
  have ht := paid.trans (Finset.sum_le_sum_of_subset_of_nonneg hF (fun f _ _ => deficit_nonneg D f))
  have hy := settled D P
  have hc : ((DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card:ℝ)+(P.size:ℝ)≤26 := by exact_mod_cast hcount
  have cap : 0≤2*(triangleCap:ℝ)*D.rho^2 := by unfold triangleCap; positivity
  nlinarith only [ht,hy,mul_nonneg (sub_nonneg.mpr hc) cap]

end
end DiskCovering.N30.Lower.B16.Individual.RimFlux
