module

public import DiskCovering.N23.Lower.Classification.SharedEarShadow
public import DiskCovering.N23.Lower.Classification.EarSelectedBudget

@[expose] public section

/-! The shared-ear shadow budget only needs distinct owners for the
selected normal faces and patch ports. Unselected supports receive
their original one-owner deficit and impose no injectivity premise. -/

namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (gapCap)

open Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem selected_shared_shadow_budget (hz : ShellNeighbors D S)
    (hinj : Function.Injective (chargeOwner D S hz))
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f) :
    1 ≤ (Fintype.card (NormalFace D S) : ℝ)*(2063/10000)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(73/400)-1+
      ((D.B : ℝ)-(Fintype.card (NormalFace D S) : ℝ)-
        2*(Fintype.card (PatchFace D S) : ℝ))*(gapCap : ℝ) := by
  have hn := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (NormalFace D S))) =>
    (shared_normal_shadow D S f).trans
      (DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal_affine (D.physical_arc _)))
  have hp := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (PatchFace D S))) =>
    (shared_short_patch_shadow D S hz f (hshort f)).trans
      (add_le_add (DiskCovering.N23.Lower.Geometry.SharedEarShadow.port_affine (portArc_mem D S hz (f.val,0)))
        (DiskCovering.N23.Lower.Geometry.SharedEarShadow.port_affine (portArc_mem D S hz (f.val,1)))))
  have hd := edgeView_demand D S hz
  rw [sum_faces D S] at hd
  have ha := charged_deficit_selected D S hz hinj
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at ha
  simp only [Fin.sum_univ_two,chargeOwner,chargeEdge] at ha
  simp only [portArc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hn hp ha
  nlinarith only [hn,hp,hd,ha]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
