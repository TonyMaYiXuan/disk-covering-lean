module

public import DiskCovering.N23.Lower.Classification.SharedEarPhase
public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseExact

@[expose] public section

/-! Exact common-phase short-ear pricing on the same original root star.
The owner argument may be its responsibility arc or its own full
footprint, provided its actual radial inequality has been established. -/

namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedEarPhase
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem short_patch_exact_phase_price_at (hz : ShellNeighbors D S)
    (f : PatchFace D S) (hf : ShortPatch D S hz f) {a b η k : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hrad₀ : U*radialT U a ≤ length (D.center
      (D.boundary.owner (D.supportOwner (portEdge D S hz f.val 0)))))
    (hrad₁ : U*radialT U b ≤ length (D.center
      (D.boundary.owner (D.supportOwner (portEdge D S hz f.val 1)))))
    (hk : 0 < k) (hη : 0 ≤ η) (hηk : η ≤ Real.pi*k)
    (hloss : k ≤ loss a+loss b) :
    edgeView D S f.val-η*edgePhase D S f.val ≤
      exactPort η k a+exactPort η k b :=
  exact_phase_price ha hb (edgePhase_mem D S f.val)
    (short_patch_phase_shadow_at D S hz f hf ha hb hrad₀ hrad₁) hk hη hηk hloss

def exactPhaseCharge (hz : ShellNeighbors D S) (a : Fin D.B → ℝ)
    (η k : ℝ) : Charge D S → ℝ
  | .inl f => pricedEnvelope .E U η (a (chargeOwner D S hz (.inl f)))
  | .inr p => exactPort η k (a (chargeOwner D S hz (.inr p)))

theorem exact_phase_demand (hz : ShellNeighbors D S)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o)))
    {η k : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (hk : 0 < k) (hηk : η ≤ Real.pi*k)
    (hloss : ∀ f : PatchFace D S,k ≤
      loss (a (chargeOwner D S hz (.inr (f,0))))+
        loss (a (chargeOwner D S hz (.inr (f,1))))) :
    1 ≤ (∑ c : Charge D S,exactPhaseCharge D S hz a η k c)+2*η := by
  have hn := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (NormalFace D S))) =>
    normal_phase_shadow_at D S f (ha _) (hrad _) hη)
  have hp := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (PatchFace D S))) =>
    short_patch_exact_phase_price_at D S hz f (hshort f)
      (ha _) (ha _) (hrad _) (hrad _) hk hη.1 hηk (hloss f))
  have hd := edgeView_demand D S hz
  have hphase := mul_le_mul_of_nonneg_left (edgePhase_budget D S) hη.1
  rw [sum_faces D S] at hd hphase
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,exactPhaseCharge,chargeOwner,chargeEdge,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at *
  nlinarith only [hn,hp,hd,hphase]

theorem uniform_exact_phase_demand (hz : ShellNeighbors D S)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o)))
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (hηk : η ≤ Real.pi*(8/125)) :
    1 ≤ (∑ c : Charge D S,exactPhaseCharge D S hz a η (8/125) c)+2*η := by
  apply exact_phase_demand D S hz hshort a ha hrad hη (by norm_num) hηk
  intro f
  have h0 := loss_lower (ha (chargeOwner D S hz (.inr (f,0))))
  have h1 := loss_lower (ha (chargeOwner D S hz (.inr (f,1))))
  linarith only [h0,h1]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
