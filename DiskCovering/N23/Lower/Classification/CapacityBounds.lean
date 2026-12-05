module

public import DiskCovering.N23.Lower.Classification.BoundaryBounds
public import DiskCovering.N23.Lower.Classification.CapacityInput
public import DiskCovering.Geometry.Circle.ArcOwnerRadius
public import DiskCovering.Geometry.CentralPatch.DiskRayCone

@[expose] public section

/-! Full physical-arc F/G bounds at the fixed small-radius upper endpoint.
Only the two fixed tangents are checked. Concavity on the entire interval,
including its square-root endpoint, comes from the shared third-radius
theorem; the older `17*r^2 <= 1` theorem is inapplicable to N23. -/
namespace DiskCovering.N23.Classification.CapacityBounds

open SupportCapacity
open scoped BigOperators
noncomputable section

theorem maxArc_le_gapCap : maxArc U ≤ (gapCap : ℝ) := by
  have ha : Real.arcsin U < Real.pi * (gapCap : ℝ) :=
    (Real.arcsin_lt_iff_lt_sin
      (show U ∈ Set.Icc (-1 : ℝ) 1 from
        ⟨by linarith [U_pos], by linarith [U_lt_quarter]⟩)
      (show Real.pi * (gapCap : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by nlinarith [gapCap_pos, Real.pi_pos],
         by nlinarith [gapCap_lt_twelfth, Real.pi_pos]⟩)).2 U_lt_boundary_sine
  exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)

theorem single_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    basicCapacity .F U a ≤ (CapacityInput.singleCost : ℝ) +
      (CapacityInput.price : ℝ) * ((gapCap : ℝ) - a) := by
  have h := TangentCertificate.sound_third CapacityInput.single_checked U_lt_third
    (show ThirdRadius.Admissible CapacityInput.single.kind from by decide +kernel)
    maxArc_le_gapCap ha
  have he : (CapacityInput.single.intercept : ℝ) -
      (CapacityInput.single.price : ℝ) * a =
      (CapacityInput.singleCost : ℝ) + (CapacityInput.price : ℝ) * ((gapCap : ℝ) - a) := by
    norm_num [CapacityInput.single, CapacityInput.singleCost, CapacityInput.price, gapCap]
    ring
  rw [he] at h
  exact h

theorem repeated_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    basicCapacity .G U a ≤ (CapacityInput.repeatCost : ℝ) +
      (CapacityInput.price : ℝ) * ((gapCap : ℝ) - a) := by
  have h := TangentCertificate.sound_third CapacityInput.repeated_checked U_lt_third
    (show ThirdRadius.Admissible CapacityInput.repeated.kind from by decide +kernel)
    maxArc_le_gapCap ha
  have he : (CapacityInput.repeated.intercept : ℝ) -
      (CapacityInput.repeated.price : ℝ) * a =
      (CapacityInput.repeatCost : ℝ) + (CapacityInput.price : ℝ) * ((gapCap : ℝ) - a) := by
    norm_num [CapacityInput.repeated, CapacityInput.repeatCost, CapacityInput.price, gapCap]
    ring
  rw [he] at h
  exact h

def cost (multiplicity : ℕ) : ℚ :=
  if multiplicity = 0 then 0 else
    if multiplicity = 1 then CapacityInput.singleCost else CapacityInput.repeatCost

def capacity (multiplicity : ℕ) (a : ℝ) : ℝ :=
  if multiplicity = 0 then 0 else
    if multiplicity = 1 then basicCapacity .F U a else basicCapacity .G U a

/-- The capacity of a used owner. Zero multiplicity is never passed to this
function in the geometric grouping below. -/
def groupCapacity (multiplicity : ℕ) (a : ℝ) : ℝ :=
  if multiplicity = 1 then basicCapacity .F U a else basicCapacity .G U a

theorem groupCapacity_eq {multiplicity : ℕ} (h : 0 < multiplicity) (a : ℝ) :
    groupCapacity multiplicity a = capacity multiplicity a := by
  simp only [groupCapacity, capacity, ite_eq_right (Nat.ne_of_gt h)]

theorem priced (multiplicity : ℕ) {a : ℝ}
    (ha : a ∈ physicalDomain U) (hcap : a ≤ (gapCap : ℝ)) :
    capacity multiplicity a ≤ (cost multiplicity : ℝ) +
      (CapacityInput.price : ℝ) * ((gapCap : ℝ) - a) := by
  by_cases h0 : multiplicity = 0
  · simp only [capacity, cost, ite_eq_left h0, Rat.cast_zero, zero_add]
    exact mul_nonneg (by norm_num [CapacityInput.price]) (sub_nonneg.mpr hcap)
  · by_cases h1 : multiplicity = 1
    · simpa only [capacity, cost, ite_eq_right h0, ite_eq_left h1] using single_bound ha
    · simpa only [capacity, cost, ite_eq_right h0, ite_eq_right h1] using repeated_bound ha

end
end DiskCovering.N23.Classification.CapacityBounds

namespace DiskCovering.N23.Classification.StrictVoronoiCover

open UnitDiskVoronoi SupportCapacity
open scoped BigOperators
noncomputable section
variable (D : StrictVoronoiCover)

theorem physical_arc (i : Fin D.B) : D.arc i ∈ physicalDomain U :=
  ⟨(D.arc_pos i).le, D.arc_le_arcsin_of_le D.rho_lt.le i⟩

theorem owner_radius_lower (i : Fin D.B) :
    U * radialT U (D.arc i) ≤ length (D.center (D.boundary.owner i)) := by
  have hp := D.anchor_rods i
  have hsq : D.rho ^ 2 ≤ U ^ 2 := by nlinarith [D.radius_nonneg, D.rho_lt, U_pos]
  have h := ArcOwnerRadius.owner_length_of_endpoints (hp.1.trans hsq) (hp.2.trans hsq)
  change Real.cos (Real.pi * D.arc i) -
    Real.sqrt (U ^ 2 - Real.sin (Real.pi * D.arc i) ^ 2) ≤ _ at h
  have he : U * radialT U (D.arc i) =
      Real.cos (Real.pi * D.arc i) - Real.sqrt (U ^ 2 - Real.sin (Real.pi * D.arc i) ^ 2) := by
    unfold radialT outerRadius radialRoot
    field_simp [U_pos.ne']
  rw [he]
  exact h

theorem owner_radius_gt_three (i : Fin D.B) : 3 < radialT U (D.arc i) := by
  obtain ⟨hs0, hsr, hc⟩ := ThirdRadius.trig_bounds U_pos U_lt_third (D.physical_arc i)
  obtain ⟨hq0, hqr, hq2⟩ := ThirdRadius.root_bounds U_pos U_lt_third (D.physical_arc i)
  have hcircle := Real.sin_sq_add_cos_sq (Real.pi * D.arc i)
  have hprod := mul_nonneg (show 0 ≤ 1 - U by linarith [U_lt_quarter])
    (sub_nonneg.mpr hqr)
  have houter : 1 - U ≤ Real.cos (Real.pi * D.arc i) - radialRoot U (D.arc i) := by
    dsimp [radialRoot] at *
    nlinarith
  change 3 < (Real.cos (Real.pi * D.arc i) - radialRoot U (D.arc i)) / U
  apply (lt_div_iff₀ U_pos).mpr
  linarith [U_lt_quarter]

theorem owner_length_gt_two_U (i : Fin D.B) :
    2 * U < length (D.center (D.boundary.owner i)) := by
  have ht := D.owner_radius_gt_three i
  have hl := D.owner_radius_lower i
  nlinarith [U_pos]

theorem witness_rod_upper (f : D.Face) {i : Fin D.m} (hi : i ∈ f.val) :
    sqDist (D.witness f) (D.center i) ≤ U ^ 2 := by
  have h := D.witness_rods f hi
  nlinarith [D.radius_nonneg, D.rho_lt, U_pos]

/-- A physical owner receives its gap deficit once, independently of how
many supported edges the later combinatorial grouping assigns to it. -/
theorem total_support_price (multiplicity : Fin D.B → ℕ) :
    (∑ i, CapacityBounds.capacity (multiplicity i) (D.arc i)) ≤
      (∑ i, (CapacityBounds.cost (multiplicity i) : ℝ)) +
        (CapacityInput.price : ℝ) * ((D.B : ℝ) * (gapCap : ℝ) - 1) := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin D.B))) =>
    CapacityBounds.priced (multiplicity i) (D.physical_arc i) (D.arc_lt_gapCap i).le)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, D.arc_sum] using h

end
end DiskCovering.N23.Classification.StrictVoronoiCover
