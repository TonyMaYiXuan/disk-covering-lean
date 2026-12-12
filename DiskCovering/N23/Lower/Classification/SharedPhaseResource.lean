module

public import DiskCovering.N23.Lower.Classification.SharedEarPhase
public import DiskCovering.N23.Lower.Classification.SharedShadowResource

@[expose] public section

/-! Phase demand and arc resources on the same actual seven charges.
No assignment of a cap endpoint to a charge is hidden by this interface. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

def phaseShadowValue (hz : ShellNeighbors D S) (η : ℝ) (a : Fin D.B → ℝ)
    (c : Charge D S) : ℝ :=
  match c with
  | .inl _ => pricedEnvelope .E U η (a (chargeOwner D S hz c))
  | .inr _ => DiskCovering.N23.Lower.Geometry.SharedEarShadow.port (a (chargeOwner D S hz c))

def phaseCorrection (η : ℝ) : ℝ :=
  (2-(Fintype.card (PatchFace D S) : ℝ)/2)*η+
    (Fintype.card (PatchFace D S) : ℝ)*η^2/(16*(8/125 : ℝ))

def packetCost (normal port : ℝ) (c : Charge D S) : ℝ :=
  match c with
  | .inl _ => normal
  | .inr _ => port

theorem packet_cost_sum (normal port : ℝ) :
    (∑ c : Charge D S,packetCost D S normal port c) =
      (Fintype.card (NormalFace D S) : ℝ)*normal+
      2*(Fintype.card (PatchFace D S) : ℝ)*port := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [packetCost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem phase_shadow_demand (hz : ShellNeighbors D S)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o)))
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    1 ≤ (∑ c : Charge D S,phaseShadowValue D S hz η a c)+phaseCorrection D S η := by
  have h := shared_phase_budget D S hz hshort a ha hrad hη
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [phaseShadowValue,chargeOwner,chargeEdge,Fin.sum_univ_two,phaseCorrection]
  linarith only [h]

theorem phase_resource_budget (hz : ShellNeighbors D S)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o)))
    {η price q : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) (hprice : 0 ≤ price)
    (resource cost : Charge D S → ℝ)
    (hresource : 1-q*(gapCap : ℝ) ≤ ∑ c : Charge D S,resource c)
    (hcost : ∀ c,phaseShadowValue D S hz η a c+price*resource c ≤ cost c) :
    1 ≤ (∑ c : Charge D S,cost c)-price+price*q*(gapCap : ℝ)+phaseCorrection D S η := by
  have hd := phase_shadow_demand D S hz hshort a ha hrad hη
  have hs := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Charge D S))) => hcost c)
  have hr := mul_le_mul_of_nonneg_left hresource hprice
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  nlinarith only [hd,hs,hr]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
